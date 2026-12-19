# Smooth sphere immersions in Lean

The proposed conclusion is `SphereQ.TwoPathComponents` in [SphereStatement.lean](SphereStatement.lean). It asks for a bijection from the path components of the space of quadruple-free immersions to the two Booleans, with prescribed values on the outward and inward parametrizations. **The conclusion is still open in this development.** The theorem `target_iff` identifies it with a statement about smooth regular homotopies.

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
| [SphereParity](SphereParity.lean), [SphereMinimum](SphereMinimum.lean) | Under `Cancellation` and `Separation`, the two components, parity criterion and minimum of one ordinary quadruple event follow. The last event is retained exactly as a germ in the proof of the minimum. |

The two arguments of [classification_of](SphereMinimum.lean) remain open.

* [Cancellation](SphereParity.lean) requires that two realizable two-way insertion comparisons from one class lead to the same class. Connecting the actual geometric event replacements by transport, proving their independence of chamber and signs, and using the mounted tests are the planned route.
* [Separation](SphereParity.lean) rules out a quadruple-free regular homotopy between the two standard parametrizations. This is where the manuscript uses the external eversion obstruction.

The Lean term `TransverseOn` controls quadruple events. It allows nongeneric double and triple tangencies elsewhere. The minimum statement uses exactly that definition. The [abstract calculation](../checks/Relations.lean) has explicit hypotheses. Its conclusions do not supply those hypotheses.

## Verification

Use Lean 4.33.1, Python 3.9 or newer and Git. The [Lake configuration](lakefile.toml) pins Mathlib and the [Sphere Eversion project](https://github.com/leanprover-community/sphere-eversion/tree/b914ed3c4c32d256747579d83a13342b0938fcd5). We use that project's proof of the parametric h-principle for immersions. Our compiler and Mathlib pins apply to all modules.

From this directory, with the pinned Mathlib and its dependencies built on `LEAN_PATH`, run

```sh
python3 verify.py --eversion /absolute/path/to/sphere-eversion --fresh
```

The last path is a clean Git checkout of the pinned revision. To use Lake for the dependencies, run `lake update`, `lake exe cache get` and `lake env python3 verify.py --fresh` here. A clean checkout can also use the [local project's Mathlib environment](../lean/README.md) with an explicit path to Sphere Eversion.

The verifier checks both source inventories, the dependency commits and the compiler version. It compiles the imported source modules into a new temporary directory, treats warnings in project files as errors, checks all requested axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and with `--fresh` runs Lean's kernel replay on the aggregate import. The [build record](verification.log) lists the audited declarations. A successful run checks the stated Lean theorems. It does not certify any unformalized step of the manuscript.
