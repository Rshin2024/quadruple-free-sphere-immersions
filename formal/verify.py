"""Compile this project, the local model and the needed SphereEversion modules.

The caller supplies a built Mathlib at the pinned revision, e.g. through
lake env. An alternate clean SphereEversion checkout can be specified
with --eversion. This script does not download code or edit toolchains.
"""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOCAL = ROOT.parent / 'lean'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
EVERSION = 'b914ed3c4c32d256747579d83a13342b0938fcd5'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
REQUIRED = {'SphereQ.smale', 'SphereQ.cross', 'SphereQ.event_chain',
            'SphereQ.path_iff_regular', 'SphereQ.open_admissible',
            'WallSwitch.change_of_chamber', 'TestSpheres.ordered_replacements',
            'SphereQ.target_iff', 'marked_comparison', 'SphereQ.relative_general_position',
            'SphereQ.insertion_chain_connected', 'SphereQ.Access.generic_in_class',
            'SphereQ.Route.route', 'SphereQ.Tubes.synthesis', 'Mount.Window.four_cross',
            'Mount.Window.five_cross', 'SphereQ.classification_of', 'SphereQ.placement_connected',
            'SphereQ.Convert.crossing_kit', 'SphereQ.Attachments.Sized.identify',
            'SphereQ.Attachments.Sweep.transport', 'SphereQ.Attachments.align',
            'SphereQ.Attachments.Pass.both_sides', 'SphereQ.Rooms.connect',
            'SphereQ.Sleeves.Input.build', 'SphereQ.Insertion.collapse',
            'SphereQ.Attachments.normalized_transport', 'SphereQ.pointed_uniqueness',
            'SphereQ.cancellation', 'SphereQ.component_surjection', 'SphereQ.no_more_than_two',
            'SphereQ.Seidel.question_1_6', 'SphereQ.even_join', 'SphereQ.sharp_count',
            'SphereQ.classification_iff_separation', 'SphereQ.Lobes.seidel',
            'SphereQ.Lobes.Round.component_eq', 'SphereQ.Lobes.Round.oriented',
            'SphereQ.Boundary.signed_boundary', 'SphereQ.Morin.eversion',
            'SphereQ.Morin.reduce_separation',
            'SphereQ.Loops.square_parity',
            'SphereQ.Loops.pulse_induction',
            'SphereQ.loop_even',
            'SphereQ.one_crossing_eversion',
            'SphereQ.separation',
            'SphereQ.every_eversion',
            'SphereQ.two_classes',
            'SphereQ.exactly_two',
            'SphereQ.component_count',
            'SphereQ.distinct_components',
            'SphereQ.parity',
            'SphereQ.classification',
            'SphereQ.Seidel.question_1_8',
            'SphereQ.Seidel.classification'}


def checked(cmd, cwd, env=None):
    p = subprocess.run(cmd, text=True, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} failed in {cwd.name}\n{p.stdout}")
    return p.stdout


def check_rev(root, rev):
    actual = checked(['git','rev-parse','HEAD'],root).strip()
    if actual != rev:
        raise SystemExit(f"Wrong dependency revision. Expected {rev}, got {actual}")
    if checked(['git','status','-uno','--porcelain'],root).strip():
        raise SystemExit(f"The source checkout at {root} has tracked modifications.")
    return actual


def manifest(folder):
    files = {}
    for row in (folder / 'sources.sha256').read_text().splitlines():
        digest,name = row.split('  ')
        p = folder / name
        if p.parent != folder or p.suffix != '.lean' or p.stem in files:
            raise SystemExit(f"Invalid inventory entry {name}")
        if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source changed: {name}")
        files[p.stem] = p
    if not files:
        raise SystemExit('No modules in inventory')
    return files


def graph(lib):
    files = manifest(ROOT)
    previous = manifest(LOCAL)
    if files.keys() & previous.keys():
        raise SystemExit('Duplicate Lean module name')
    files.update(previous)
    pending = ['SphereProgress']
    deps = {}
    while pending:
        name = pending.pop()
        if name in deps:
            continue
        if name.startswith('SphereEversion.'):
            files[name] = lib.joinpath(*name.split('.')).with_suffix('.lean')
        code = files[name].read_text()
        modules = set(re.findall(r'^(?:public )?(?:meta )?import (\S+)',code,re.M))
        deps[name] = {m for m in modules if not m.startswith(('Mathlib.', 'Std.', 'Lean.'))
                      and m not in ('Mathlib','Std','Init')}
        pending.extend(sorted(deps[name]))
    if files.keys() != deps.keys():
        raise SystemExit(f"Unreachable sources: {files.keys()-deps.keys()}")
    return files,deps


def reports(code, output):
    expected = re.findall(r"^#print axioms (\S+)",code,re.M)
    found = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|"
                       r"(does not depend on any axioms))\s*$",output,re.M)
    if sorted(expected) != sorted(n for n,_,_ in found):
        raise RuntimeError("Unexpected or missing axiom reports:\n"+output)
    for name,axioms,none in found:
        if not none:
            extra = set(map(str.strip,axioms.split(','))) - STANDARD
            if extra:
                raise RuntimeError(f"Unexpected axioms in {name}: {extra}")
    return set(expected)


def check_all():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--eversion',type=Path,default=ROOT/'.lake/packages/SphereEversion')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--fresh',action='store_true',
                        help='Replay the safe nonpartial declarations in a fresh Lean kernel')
    args = parser.parse_args()
    env = os.environ.copy()
    lean = shutil.which('lean')
    if not lean:
        raise SystemExit('Lean is missing')
    toolchain = checked([lean,'--version'],ROOT,env).strip()
    if 'version 4.33.1,' not in toolchain:
        raise SystemExit(f"Wrong compiler: {toolchain}")
    ev = args.eversion.resolve()
    paths = [Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    math = {p for p in paths if (p/'Mathlib/Geometry/Manifold/Instances/Sphere.olean').is_file()}
    if len(math) != 1:
        raise SystemExit('Expected a single prebuilt Mathlib checkout on LEAN_PATH')
    print(toolchain)
    print('Mathlib', check_rev(next(iter(math)),MATHLIB))
    print('SphereEversion', check_rev(ev,EVERSION))
    files,deps = graph(ev)
    print('Sources',len(files),'including dependencies',flush=True)
    done, audited = set(), set()
    ev_modules = {m for m in files if m.startswith('SphereEversion.')}
    with tempfile.TemporaryDirectory(prefix='sphere-proof-') as work:
        env['LEAN_NUM_THREADS'] = '3'
        paths = [p for p in paths if not any((p/f).exists() for f in
                 ['SphereEversion/Global/Immersion.olean','SphereMaps.olean','Seams.olean'])]
        env['LEAN_PATH'] = os.pathsep.join([work,*map(str,paths)])
        def compile_one(m):
            path = files[m]
            folder = ev if m in ev_modules else path.parent
            obj = Path(work).joinpath(*m.split('.')).with_suffix('.olean')
            obj.parent.mkdir(exist_ok=True,parents=True)
            options = (['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
                       if m in ev_modules else ['-DwarningAsError=true'])
            text = checked([lean,*options,'-o',str(obj),str(path.relative_to(folder))],folder,env)
            if not obj.is_file():
                raise RuntimeError(f"No object produced for {m}")
            if m in ev_modules:
                return '',set()
            return text,reports(path.read_text(),text)
        todo,tasks,logs = set(deps),{},{}
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while todo or tasks:
                for m in sorted(todo):
                    if deps[m] <= done:
                        tasks[pool.submit(compile_one,m)] = m
                        todo.remove(m)
                if not tasks:
                    raise SystemExit('Cycle in import graph')
                ready,_ = concurrent.futures.wait(tasks,
                            return_when=concurrent.futures.FIRST_COMPLETED)
                for future in ready:
                    module = tasks.pop(future)
                    output,names = future.result()
                    done.add(module)
                    audited.update(names)
                    logs[module] = output
                    print('Compiled',module,flush=True)
        for m in sorted(logs):
            if logs[m].strip():
                print(logs[m].rstrip())
        if not REQUIRED <= audited:
            raise SystemExit(f"Missing required declarations: {REQUIRED-audited}")
        print(len(done)-len(ev_modules),'project modules checked, plus',
              len(ev_modules),'SphereEversion modules.')
        print(len(audited),'distinct declarations with audited axiom reports.',flush=True)
        if args.fresh:
            print(checked(['leanchecker','-v','--fresh','SphereProgress'],ROOT,env).rstrip())
    print('All requested checks passed.')


if __name__ == '__main__':
    check_all()
