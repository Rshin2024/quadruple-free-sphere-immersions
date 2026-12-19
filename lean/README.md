# Local Lean proof guide

This directory contains the four-disk calculation. The [global development](../formal/) imports it and proves the classification. The limitations described here concern this local directory alone.

Read [MarkedComparison.lean](MarkedComparison.lean) and [Certificate.lean](Certificate.lean) first. The formal theorem concerns one explicit deformation of four labeled planes. The group of sign choices in the main theorem is the set of eight normal directions of the fourth plane in the chosen coordinates. Source coorientations are handled separately.

## Statement

The only inputs to `marked_comparison` are a positive real length L, a positive width η at most L/1000000, and three signs. The source is the disjoint union of three retained copies of the real two-plane and a fourth copy. The target is a triple of real numbers. Spatial length squared uses the sum of the three squares, even where the product topology is used for differentiability. The clocks cover all real times. Before time −2 and after time 2 the model is stationary.

The proof uses the maps themselves, with no assumptions about how many preimages they have. It checks separate smoothness in the sense that every individual sheet is jointly smooth in space and time. Its spatial differential is injective and each time slice is injective on each sheet. No four distinct source points have the same image. The first three marked preimages move, with planar coordinates (s,s) on their own sheets. The map, collars, support, derivatives, four exit circles and endpoint counts refer to this same parametrization.

The terminal insertion ball has eight spatial triples. The entire four-plane chart has twelve. The sheet labels, exact positions and coincidences inside and outside the cut are accessible separately. These assertions do not count unrelated triples elsewhere on the immersed sphere.

## Checking from source

The recorded run used Lean 4.33.1, Mathlib tag v4.33.1 at commit `0df444a360eaa60ab8c11dca51a86af692955474`, Git and Python. The development machine already had the compiled libraries. No local project binaries are distributed. With Elan, Git, Python 3.9+ and network access for initial dependencies, run from this directory

    lake update
    lake exe cache get
    lake env python3 verify.py --fresh

A compatible prebuilt checkout can instead be supplied directly on LEAN_PATH together with its compiled dependencies and the pinned Lean binaries on PATH. The verifier checks the resolved Mathlib Git revision. Use a clean dependency checkout.

- The script checks the expected source inventory, the bundled file digests and reachability from MarkedComparison. It recompiles in dependency order into a fresh temporary directory, with warnings treated as errors.
- It checks every requested axiom report against the allowlist of `propext`, `Classical.choice` and `Quot.sound`. A declaration using no axioms is accepted. The main theorems must be present. See [verification.log](verification.log) for the run.
- By default each module is replayed by Lean’s own `leanchecker` against its imports. The `--fresh` option also replays safe nonpartial declarations, including dependencies, into a fresh environment. It may take several minutes. This uses Lean's kernel. It is not an independent verifier.
- For a faster typecheck use `lake env python3 verify.py --no-replay`. For development after intentionally editing the sources use `lake build`. The scripted reproduction checks hashes of the released sources.

## Guide to the proof files

| Question | Sources and useful declarations |
| --- | --- |
| What does the timed movie do? | Assembly, Movie, Collars, Glued and Certificate. See `ChartMovie.LocalComparison`, `complete`, `local_comparison` and `no_four`. |
| Are the disks well defined? | Profile, Graph, Round and DiskBridge give the meridians, graph motion and passage to parametrized disks. `MarkedProfile.Pinch.collapse` tests loss of interior positivity. |
| Is the fourth bend embedded? | Bend, FullTube, Frame and BendBridge give the separation estimates, smooth frames, cap, base and shortening. Fusion joins them to the moving disks. |
| Can four distinct source points coincide? | Clearance and LocalMove give the scalar exclusion test. Fusion and Glued give the direct cube argument and take account of repeated sheet labels and unmodified exteriors. |
| Do the maps have the prescribed endpoint? | Endpoints, Round, Sleeves, FarTriples. See `ChartMovie.Sleeves.annulus_iff`, `four_ports` and `ChartMovie.explicit_twelve`. |
| Do signed assignments agree? | Labels and Additional derive the determinant and side calculations. See `MarkedLabels.signed_check`, `changed_weight`, `MarkedAdditional.actual_weights` and `same_number`. The latter allows a proper matching of the three signed directions. |
| Does substitution work on another source? | Pasting and Seams. See `ChartMovie.Pasting.smooth_substitution`, `multiplicity`, `chart_twelve`, `chart_ports` and `source_transverse`. BadCoding exhibits a discontinuous substitution preserving the image sets if the source coordinate condition is dropped. |
| Can the bubble shrink with a fixed exterior? | Taper. See `MarkedTaper.Window.contraction` and `source_chart`. This keeps the exterior fixed in C11 and uses the new axial coordinate for the taper. |
| Can a common width be chosen? | Routing. See `Routing.normal_differential`, `ChartsNear.of_derivative`, `uniform_tapers` and `SliceTest.fixed_time_charts_fail`. The last is a counterexample to a weaker uniformity argument. |

## Boundaries of the result

**Local versus global.** The complete four-plane movie is explicit. `ChartMovie.Pasting.Chart` is instead a hypothesis about a given straightened event. It requires an isolated family, coverage of the old chart through radius 60L, no unaccounted preimages there and no old quadruple outside the protected region. For regularity the original family must be regular in each source chart, and `SmoothCodeAt` must hold near every point whose original image is within 21L. The proof uses agreement on an open neighborhood elsewhere. The coordinate construction from a generic immersion uses inverse function and isotopy extension arguments in C1, C8 and A3.

**Exterior tubes.** The compactness lemma assumes a fixed continuous motion of the cores, the three exclusions in A2 and local injectivity of appropriate space-time charts. It does not construct that motion. Multiplicity control alone allows discontinuous tapers. Smooth geometric movies use jointly smooth positive tapers, separate foot collars and protected terminal assemblies. See A2–A5.

**Orientation.** The relative winding test is an obstruction to a particular labeled swap. The formal endpoint calculations do not prove degree invariance for arbitrary proper movies. The proof of that invariance is in C6. The normalization of the connected sphere after releasing boundaries, the arbitrary rotation in C11 and the remaining global arguments are mathematical proofs in the article and review.
