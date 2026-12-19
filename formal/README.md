# Seidel’s Question 1.6 in Lean

The result in this snapshot is the upper bound **at most two**, the previously missing direction of the component count. The proof of this direction is independent of the known obstruction to a sphere eversion.

## Exact conclusion

[SeidelBound.lean](SeidelBound.lean) proves

```lean
theorem at_most_two : Nonempty (Components ↪ Bool)
```

An embedding here is an injective function. This statement rules out three different components and also excludes infinitely many components. No finiteness premise or default cardinal value is needed. The companion theorem `three_immersions` states the bound directly in terms of the existence of smooth regular homotopies.

- [SphereMaps.lean](SphereMaps.lean) defines the unit sphere, smooth immersions and the predicate excluding four distinct preimages. The range uses three real coordinates. The linear coordinate equivalences are given there as well.
- [SmoothSpace.lean](SmoothSpace.lean) equips smooth maps with the topology of compact-open convergence of values and derivatives in sphere charts.
- [SpherePath.lean](SpherePath.lean) defines `Components` as Mathlib’s `ZerothHomotopy` of the admissible map space. It proves equivalence of the path and smooth regular homotopy descriptions.
- [SphereStatement.lean](SphereStatement.lean) defines `TwoPathComponents`, which additionally requires the two specified round representatives to be distinct.

For a short independent reading of the statement, [ReadStatement.lean](../checks/ReadStatement.lean) restates the admissibility and deformation predicates in terms of manifold derivatives, four distinct preimages and a smooth family with given ends. This statement is derived directly from the theorem above. It is checked separately from the aggregate build.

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

## How the upper bound closes

1. [CrossingPlacement.lean](CrossingPlacement.lean) connects any two classes by a finite chain of realizable reciprocal insertion comparisons.
2. [AxisSweep.lean](AxisSweep.lean) proves normalized transport. [Reduction.lean](Reduction.lean) uses it with the mounted tests, the chamber change and descent to prove cancellation. Thus all reciprocal neighbors of one class coincide.
3. [SphereParity.lean](SphereParity.lean) shortens a chain by deleting consecutive pairs of edges. A chain of even length has equal ends. A chain of odd length leaves one edge.
4. [SeidelBound.lean](SeidelBound.lean) supplies the cancellation argument to these results. Once two distinct components are given, every other component equals one of them. It also proves sufficiency of even count for the endpoints of a transverse family.

The lower bound is separate. The input `Separation` says the outward and inward parametrizations admit no quadruple-free regular homotopy. This is the Max–Banchoff result used by the paper. The theorem `full_of_eversion` displays that hypothesis explicitly. Its use in the ordinary mathematical proof is independent of a Lean formalization of the cited classical theorem.

The Lean term `TransverseOn` controls quadruple events. It allows nongeneric double and triple tangencies elsewhere. The minimum statement uses exactly that definition. The [abstract calculation](../checks/Relations.lean) has explicit hypotheses. Its conclusions do not supply those hypotheses.

## Verification

Use Lean 4.33.1, Python 3.9 or newer and Git. The [Lake configuration](lakefile.toml) pins Mathlib and the [Sphere Eversion project](https://github.com/leanprover-community/sphere-eversion/tree/b914ed3c4c32d256747579d83a13342b0938fcd5). We use that project's proof of the parametric h-principle for immersions. Our compiler and Mathlib pins apply to all modules.

From this directory, with the pinned Mathlib and its dependencies built on `LEAN_PATH`, run

```sh
python3 verify.py --eversion /absolute/path/to/sphere-eversion --fresh
```

The last path is a clean Git checkout of the pinned revision. To use Lake for the dependencies, run `lake update`, `lake exe cache get` and `lake env python3 verify.py --fresh` here. A clean checkout can also use the [local project's Mathlib environment](../lean/README.md) with an explicit path to Sphere Eversion.

The verifier checks both source inventories, the dependency commits and the compiler version. It compiles the imported source modules into a new temporary directory, treats warnings in project files as errors, checks all requested axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and with `--fresh` runs Lean's kernel replay on the aggregate import. The [build record](verification.log) lists the audited declarations. After a conventional Lake build in this directory, the optional expanded statement can also be checked with `lake env lean -DwarningAsError=true ../checks/ReadStatement.lean`. A successful run checks the stated Lean theorems. It does not certify any unformalized step of the manuscript.
