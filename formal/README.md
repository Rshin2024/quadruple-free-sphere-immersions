# Smooth sphere immersions in Lean

**Lean proves that two representatives suffice.** The theorem [SphereQ.Seidel.question_1_6](QuestionOneSix.lean) answers [Question 1.6](https://arxiv.org/pdf/2506.21130#page=3) in the negative. It is stated for the unit sphere in Euclidean three-space, with smooth manifold derivatives and extended fiber cardinality strictly below four. One representative is the standard inclusion.

The theorem [SphereQ.no_more_than_two](SphereUpper.lean) proves finiteness and an upper bound of two for the actual path components. It follows from an explicit surjection from the two Booleans. All the perturbation, transport and insertion relations needed here are proved. The same file proves that an even number of ordinary quadruple events suffices and that one such event is the minimum between different classes.

**The lower bound is separate.** [SphereQ.classification_iff_separation](SphereUpper.lean) reduces the full statement with the two prescribed representatives and the parity criterion to the impossibility of a quadruple-free eversion. The manuscript uses the published eversion obstruction. That step is still open in Lean at this revision.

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

The Lean predicate `TransverseOn` controls quadruple events. It allows nongeneric double and triple tangencies elsewhere. The minimum statement uses exactly that definition. The [earlier abstract calculation](../checks/Relations.lean) is separate from the proof of the upper bound.

## Verification

Use Lean 4.33.1, Python 3.9 or newer and Git. The [Lake configuration](lakefile.toml) pins Mathlib and the [Sphere Eversion project](https://github.com/leanprover-community/sphere-eversion/tree/b914ed3c4c32d256747579d83a13342b0938fcd5). We use that project's proof of the parametric h-principle for immersions. Our compiler and Mathlib pins apply to all modules.

From this directory, with the pinned Mathlib and its dependencies built on `LEAN_PATH`, run

```sh
python3 verify.py --eversion /absolute/path/to/sphere-eversion --fresh
```

The last path is a clean Git checkout of the pinned revision. To use Lake for the dependencies, run `lake update`, `lake exe cache get` and `lake env python3 verify.py --fresh` here. A clean checkout can also use the [local project's Mathlib environment](../lean/README.md) with an explicit path to Sphere Eversion.

The verifier checks both source inventories, the dependency commits and the compiler version. It compiles the imported source modules into a new temporary directory, treats warnings in project files as errors, checks all requested axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and with `--fresh` runs Lean's kernel replay on the aggregate import. The [build record](verification.log) lists the audited declarations. A successful run checks the stated Lean theorems. It does not certify any unformalized step of the manuscript.
