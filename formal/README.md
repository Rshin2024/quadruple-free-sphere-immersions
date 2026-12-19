# Smooth sphere immersions in Lean

**The classification is proved in Lean.** Start with [MainTheorem.lean](MainTheorem.lean) for the statements of Theorem 1.1 and Corollary 1.2. [Seidel.classification](Seidel.lean) states the result in Euclidean coordinates. It gives each smooth immersion with every fiber of extended cardinality below four a unique choice between the inclusion and the antipodal map. The witnessing regular homotopy is jointly smooth, with all fibers remaining below four.

[SphereClassification.lean](SphereClassification.lean) contains the complete path-component count, the distinction between the two embeddings, the parity criterion, and the eversion obstruction. [SphereUpper.lean](SphereUpper.lean) proves the upper bound without the obstruction. This separation makes it possible to inspect the proof of [Question 1.6](https://arxiv.org/pdf/2506.21130#page=3) independently.

For [Question 1.8](https://arxiv.org/pdf/2506.21130#page=4), the [general statement](SeidelCorollaries.lean) gives a homotopy to an embedding for every admissible map. The more specific [QuestionOneEight.lean](QuestionOneEight.lean) identifies the inward endpoint for smooth realizations by exact unit circular lobes with a narrow bridge. [Lobes.lean](Lobes.lean) includes the coorientation, absence of a third preimage, the double circle and a class of asymmetric profiles. The identification of arbitrary drawings by planar graph isotopy in the manuscript is separate.

A [short statement check](../checks/Statement.lean) spells out the hypotheses without using the project’s definitions. In particular, it forbids four distinct preimages by listing the six ways that a pair can agree.

## Reading the code

[SphereProgress.lean](SphereProgress.lean) imports the development, including the [local comparison](../lean/). The entries below give the mathematical scope of the Lean theorems. Each file spells out the precise hypotheses.

| Result | What is proved |
| --- | --- |
| [SphereMaps](SphereMaps.lean), [SpherePath](SpherePath.lean) | The domain is the unit sphere in Euclidean three-space. Smoothness and immersion use manifold derivatives. Continuous paths in the compact-open smooth topology on admissible maps give smooth homotopies with the same endpoints, and conversely. |
| [SmaleConnectivity](SmaleConnectivity.lean) | Any two smooth immersions of the sphere in three-space are regularly homotopic if quadruple points are allowed. The construction connects the formal derivatives and invokes the immersion h-principle. |
| [GP](GP.lean), [AccessGeneric](AccessGeneric.lean) | A regular homotopy with free endpoints admits an arbitrarily small perturbation, fixed on both closed tails, whose quadruple events are ordinary. Each class in an open target has a representative satisfying the double and triple transversality conditions. |
| [SphereCrossing](SphereCrossing.lean) | At an ordinary quadruple event, the preceding map can be joined to a specified modified map by a quadruple-free regular homotopy. The definition of ordinary includes uniqueness at the event time and rank conditions. |
| [SphereEvents](SphereEvents.lean), [SphereReverse](SphereReverse.lean) | For a movie transverse in the stated sense, the event times form a finite set. The endpoint classes are connected by a chain of two-way insertion comparisons of exactly that length. The theorem [insertion_chain_connected](GP.lean) obtains such a chain between **any** two classes in three-space. |
| [RouteRelative](RouteRelative.lean) | A simultaneous relative perturbation of arcs and the background achieves the three required incidence exclusions with prescribed collars, moving feet and fixed end configurations. See the hypotheses of `Seed`. |
| [Tube](Tube.lean) | Given moving solid charts and foot data with the stated rank, clearance and axis properties, the four-finger construction gives a smooth regular homotopy on the original source. Widths and radii may vary. The local assembly has eight triple values. |
| [SwitchRealized](SwitchRealized.lean) | A local change of chamber is realized on an immersed sphere under the stated patch and clearance hypotheses. |
| [TestSpheres](TestSpheres.lean) | The auxiliary test configurations, events and ordered replacements are verified on disjoint spheres. |
| [MountWindow](MountWindow.lean), [MountCrossing](MountCrossing.lean), [MountSigned](MountSigned.lean) | The test configurations are mounted near an isolated sheet on a single source sphere, with the local comparisons and orientation calculations. |
| [ConvertEvent](ConvertEvent.lean), [CrossingPlacement](CrossingPlacement.lean) | A crossing and its time reversal supply actual stationary insertion data, including physical scales, source disks and arbitrarily small widths. |
| [PlacementClass](PlacementClass.lean), [LayoutClass](LayoutClass.lean), [PlaceAngles](PlaceAngles.lean) | Shrinking, recutting, matching orientations and relabeling are proved for parametrized maps. |
| [FootPath](FootPath.lean), [MovingVelocity](MovingVelocity.lean), [Room](Room.lean), [Sleeve](Sleeve.lean) | Four disjoint source disks move with prescribed ends. So do transverse approach velocities, ambient charts and solid tubes. |
| [AxisSweep](AxisSweep.lean), [Zoom](Zoom.lean) | Relative routing and thickening give transport with the prescribed ends. The proof accommodates different units and cuts. |
| [Read](Read.lean), [Relation](Relation.lean) | The mounted test events give the four- and five-sphere identities. Commutation is proved using disjoint mounting windows. |
| [Descent](Descent.lean), [Reduction](Reduction.lean) | Pointed comparisons imply unpointed cancellation by passing through single sheets and comparing placements in a common exterior region. |
| [SphereParity](SphereParity.lean), [SphereMinimum](SphereMinimum.lean), [SphereUpper](SphereUpper.lean) | Cancellation is proved. The even direction and the one-event minimum follow, with the last event retained as a germ. |
| [Parity](Parity.lean), [EversionLowerDegree](EversionLowerDegree.lean) | Ordering the four preimages gives a compact boundary count. The two orders at a tie cancel modulo two. The two end counts therefore have the same parity in a regular square. |
| [Loop](Loop.lean), [Pulse](Pulse.lean) | A deformation of the tangent maps, a quaternion lift, decomposition at negative real values and the relative parametric immersion theorem give an even representative for each based loop. |
| [Morin](Morin.lean) | The explicit symmetric crossing produces an eversion with one event. A free eversion would therefore contradict the based-loop count. |
| [SphereClassification](SphereClassification.lean) | The two bounds give the full classification and both directions of the parity criterion. |
| [FullGP](FullGP.lean), [FullGPLocus](FullGPLocus.lean) | A further perturbation preserves the count and makes the ordered pair and triple loci transverse. For generic endpoints the loci admit smooth local coordinates with the prescribed boundary behavior. |
| [FingerMarked](FingerMarked.lean), [FingerScale](FingerScale.lean) | An arbitrary exit direction at a marked triple gives an extraction in each chosen octant, with a fixed exterior and the original radial sign. The solid model and the source identification are explicit. |
| [RelativeDisks](RelativeDisks.lean), [RelativeUnparametrized](RelativeUnparametrized.lean), [RelativeCycles](RelativeCycles.lean) | A signed boundary count proves invariance for the moving rims. Exchanging two tips forces a fourfold point. Both cyclic assignments are realized. |

The predicate `TransverseOn` controls quadruple events, allowing tangencies elsewhere. The stronger predicate [FullGP.Generic](FullGPData.lean) imposes transversality on all three ordered multiple loci. Their achievable counts agree for generic endpoints. The [earlier abstract calculation](../checks/Relations.lean) is separate from the proof of the upper bound.

## Verification

Use Lean 4.33.1, Python 3.9 or newer and Git. The [Lake configuration](lakefile.toml) pins Mathlib and the [Sphere Eversion project](https://github.com/leanprover-community/sphere-eversion/tree/b914ed3c4c32d256747579d83a13342b0938fcd5). We use that project's proof of the parametric h-principle for immersions. Our compiler and Mathlib pins apply to all modules.

From this directory in a clean checkout, run

```sh
lake update
lake exe cache get
lake env python3 -B verify.py --fresh
```

For a conventional incremental build use `lake build SphereProgress`. The source verifier always uses an empty temporary object directory. Its default parallelism is two modules, adjustable with `--jobs N`.

If the pinned Mathlib and its dependencies are already on `LEAN_PATH`, the equivalent command is

```sh
python3 verify.py --eversion /absolute/path/to/sphere-eversion --fresh
```

The last path is a clean Git checkout of the pinned revision. A clean checkout can also use the [local project's Mathlib environment](../lean/README.md) with an explicit path to Sphere Eversion.

The verifier checks both source inventories, the dependency commits and the compiler version. It compiles the imported source modules into a new temporary directory, treats warnings in project files as errors, checks all requested axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and with `--fresh` runs Lean's kernel replay on the aggregate import. The [build record](verification.log) lists the audited declarations. The replay uses Lean’s own kernel. A successful run checks the stated Lean theorems. It does not certify any unformalized step of the manuscript.
