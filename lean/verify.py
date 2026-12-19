"""Check all proof modules from source using Lean, then replay them.

Use in a pinned Lean + Mathlib environment, e.g. lake env python3 verify.py
Only the standard library of Python 3.9+ is required. No network calls.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from collections import defaultdict

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ("-DwarningAsError=true",)
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def run(args, env):
    res = subprocess.run(args, cwd=ROOT, env=env, check=False, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if res.stdout:
        print(res.stdout.rstrip(), flush=True)
    if res.returncode:
        raise SystemExit(f"Failed with status {res.returncode} in {args[0]}")
    return res.stdout


EXPECTED = set("""
Additional Assembly BadCoding Bend BendBridge Certificate Clearance Collars
DiskBridge Endpoints FarTriples Frame FullTube Fusion Glued Graph Labels
LocalMove MarkedComparison Movie Pasting Profile Round Routing Seams Sleeves Taper
""".split())
REQUIRED = {
    "marked_comparison",
    "ChartMovie.local_comparison",
    "ChartMovie.Sleeves.four_ports",
    "ChartMovie.explicit_twelve",
    "ChartMovie.Pasting.smooth_substitution",
    "ChartMovie.Pasting.source_transverse",
    "ChartMovie.Pasting.BadCoding.counterexample",
    "MarkedLabels.changed_weight",
    "MarkedAdditional.actual_weights",
    "Routing.uniform_tapers",
    "MarkedTaper.Window.contraction",
}


def modules():
    sources = {p.stem: p.read_text(encoding="utf-8") for p in ROOT.glob("*.lean")}
    if sources.keys() != EXPECTED:
        raise SystemExit("Unexpected source inventory. Missing " +
                         str(sorted(EXPECTED - sources.keys())) +
                         ", extra " + str(sorted(sources.keys() - EXPECTED)))
    recorded = (ROOT / "sources.sha256").read_text().splitlines()
    hashes = [hashlib.sha256(f.read_bytes()).hexdigest() + "  " + f.name
              for f in sorted(ROOT.glob("*.lean"))]
    if hashes != recorded:
        raise SystemExit("The Lean sources differ from the recorded inventory.")
    by_module = defaultdict(set)
    for module, src in sources.items():
        for dep in re.findall(r"^import (\S+)", src, re.M):
            if dep in sources:
                by_module[module].add(dep)
            elif not dep.startswith("Mathlib."):
                raise SystemExit(f"unknown import {dep} in {module}")
    reachable = set()
    todo = ["MarkedComparison"]
    while todo:
        current = todo.pop()
        if current not in reachable:
            reachable.add(current)
            todo.extend(by_module[current])
    if reachable != EXPECTED:
        raise SystemExit("A module is not imported by the main file.")
    ordered = []
    while set(sources).difference(ordered):
        tobuild = [k for k in sorted(set(sources).difference(ordered))
                   if by_module[k].issubset(ordered)]
        if not tobuild:
            raise SystemExit("import cycle")
        ordered.extend(tobuild)
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-replay", action="store_true",
                        help="typecheck without a second replay of the declarations")
    parser.add_argument("--fresh", action="store_true",
                        help="also replay safe, nonpartial declarations from a fresh environment")
    args = parser.parse_args()
    ordered = modules()
    env = os.environ.copy()
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    if not lean or (not checker and (not args.no_replay or args.fresh)):
        raise SystemExit("The pinned Lean distribution is required.")
    if "version 4.33.1," not in run([lean, "--version"], env):
        raise SystemExit("Expected Lean 4.33.1")
    with tempfile.TemporaryDirectory(prefix="marked-comparison-") as temp:
        p = env.get("LEAN_PATH", "").split(os.pathsep)
        exclude = {ROOT, ROOT / ".lake" / "build" / "lib" / "lean"}
        p = [q for q in p if q and Path(q).resolve() not in exclude]
        env["LEAN_PATH"] = os.pathsep.join([temp, *p])
        mathlibs = {Path(q).resolve() for q in p
                    if (Path(q) / "Mathlib/Analysis/SpecialFunctions/SmoothTransition.olean").is_file()}
        if len(mathlibs) != 1:
            raise SystemExit("Run with one prebuilt Mathlib checkout on LEAN_PATH.")
        rev = subprocess.check_output(["git", "-C", str(next(iter(mathlibs))),
                                       "rev-parse", "HEAD"], text=True).strip()
        if rev != MATHLIB:
            raise SystemExit(f"Expected Mathlib {MATHLIB}, got {rev}")
        print("Mathlib revision", rev, flush=True)
        count = 0
        independent = 0
        checked = set()
        for m in ordered:
            source = f"{m}.lean"
            contents = (ROOT/source).read_bytes()
            print("Checking", source, hashlib.sha256(contents).hexdigest(), flush=True)
            obj = str(Path(temp) / f"{m}.olean")
            out = run([lean, *FLAGS, "-o", obj, source], env)
            declared = re.findall(r"^#print axioms ([^\s]+)", contents.decode("utf-8"), re.M)
            data = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]+)\]|(does not depend on any axioms))\s*$", out, re.M)
            if sorted(x[0] for x in data) != sorted(declared):
                raise SystemExit(f"Missing, malformed or unexpected axiom report in {source}")
            for name, axioms, none in data:
                if none:
                    independent += 1
                else:
                    unexpected = set(map(str.strip, axioms.split(","))) - STANDARD
                    if unexpected:
                        raise SystemExit(f"Unexpected axioms for {name}: {unexpected}")
                checked.add(name)
            count += len(data)
        if not count or not REQUIRED <= checked:
            raise SystemExit("Missing primary theorem checks: " + str(sorted(REQUIRED - checked)))
        print("Modules compiled", len(ordered), flush=True)
        print("Axiom reports checked", count, "including", independent, "without any axioms", flush=True)
        if not args.no_replay:
            for m in ordered:
                run([checker, "-v", m], env)
        if args.fresh:
            run([checker, "--fresh", "-v", "MarkedComparison"], env)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
