# Auxiliary checks

The three Python scripts use exact integer, rational or quadratic arithmetic. Run them from the repository root with `make check`.

- `check_local.py` evaluates 1,536 relative counts in 384 configurations. These use the intersection locations and coorientation conventions of Appendix C of the paper. This calculation cannot prove the existence of a relative homotopy.
- `check_signs.py` computes eligible omissions in the four-sphere test, then checks the orders and signs in the five-sphere test. It uses a small rectangular circuit instead of the circle in Section 8. The two circuits give the same crossing counts.
- `audit_checks.py` checks identities and the alternative argument in the archived review. Its designations A1, B2 and B3 refer to [these notes](../archive/v3/notes.pdf).

## Statement check

[Statement.lean](Statement.lean) imports the complete formal proof and gives two further theorems whose statements use no project-specific notions of admissibility or homotopy. The sphere is a metric unit sphere, immersivity is expressed with the manifold differential, and quadruple freeness is a disjunction of the six possible equalities among four points with the same image. The condition on the deformation is tested on the closed interval. Smooth retiming proves equivalence with the all-real convention of the main development.

Run `make prepare-lean` and then `make check-statement` in the repository root. This checks the two conversions against the compiled project, prints the axiom reports, and replays the statement module together with its imports in a fresh Lean kernel. See the [standalone replay log](../verification/statement.log).

## Assumptions of the separate algebra check

[Relations.lean](Relations.lean) is separate from the real-variable development in [lean](../lean/). It imports only the Lean standard library. The two main implications are conditional.

1. `InsertionRelations.pointed` assumes the four-sphere comparisons, commutation of adjacent operations and, at each initial class, a loop with five occurrences of each of two adjacent operations. It proves that all available signed operations coincide and are involutions, for every order of the ten crossings. At the two extreme sign counts, the same operation is used for both symbols.
2. `InsertionRelations.classification` works on an arbitrary set of classes. Its hypotheses are a common involution, two distinct classes, reachability from the first, a decomposition into successive applications of the involution, and existence of a single-event transition to its image. It proves exhaustion by those two classes, the parity criterion and the minimum crossing count between distinct classes.

The geometric constructions are in the manuscript and the [global Lean development](../formal/). Its proof of the classification is independent of this abstract calculation. The second implication has separate hypotheses from the first. The passage from pointed classes to a common unpointed operation uses the change of chamber in Sections 6 and 9.

Run `make relations` at the repository root with the Lean toolchain recorded in `lean/lean-toolchain`. No compiled files are distributed.
