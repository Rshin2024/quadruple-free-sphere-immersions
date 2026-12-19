# Regular homotopies of immersed spheres without quadruple points

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Global Lean development](formal/) · [Local model](lean/) · [Verification log](formal/verification.log)

**There are exactly two path components.** Consider a smooth immersion of the unit sphere in three-space with at most three preimages per point. A regular homotopy preserving this bound can take it to exactly one of the maps $x \mapsto x$ and $x \mapsto -x$. Two such immersions lie in the same component precisely when an unrestricted transverse regular homotopy between them has an even number of quadruple events. Between different components the minimum is one.

For a short review, [Statement.lean](checks/Statement.lean) states the classification using smooth maps, injective derivatives and the six possible equalities among four preimages. [MainTheorem.lean](formal/MainTheorem.lean) states Theorem 1.1 and Corollary 1.2 of the paper. The proof uses actual sphere maps, with no quotient by source reparametrization.

| Question | Lean result |
| --- | --- |
| [Seidel 1.6](https://arxiv.org/pdf/2506.21130#page=3) asks if there are more than two classes. | **No.** [Seidel.classification](formal/Seidel.lean) gives the unique representative in Euclidean coordinates. [component_count](formal/SphereClassification.lean) proves finiteness and cardinality two for the topological path components. |
| [Seidel 1.8](https://arxiv.org/pdf/2506.21130#page=4) asks if reaching an embedding from the two-lobed sphere requires a quadruple point. | **No.** The [general theorem](formal/SeidelCorollaries.lean) supplies an embedded endpoint for every admissible immersion. [The circular models](formal/QuestionOneEight.lean) reach the inward embedding. The overlap and rounding scale are arbitrary within the stated bounds. |

**Status.** The classification, parity criterion, sharp count and two-lobed examples are proved in Lean. The proof of the lower bound includes the eversion obstruction. The [proof guide](formal/) explains the statements and verification. This is an AI-assisted research manuscript pending independent mathematical review. The Lean results concern the precise definitions in the code. No claim of publication or priority is made.

## Reading the proof

| Part | Contents |
| --- | --- |
| Sections 1–2 | The questions, conventions, general position and parametrized gluing |
| Sections 3–4 | Transport of thin tubes and the four-finger insertion in a chosen chamber |
| Section 5 | Replacement of a single quadruple event on its original four disks |
| Section 6 | Changing the chamber by reversing one ordinary finger |
| Sections 7–8 | Four and five auxiliary spheres and the resulting relations on classes |
| Section 9 | Proof of the classification and the application to the surface of revolution |
| Appendix A | Smooth meridian formulas |
| Appendix B | Extraction starting directly from an isolated marked triple |
| Appendix C | The obstruction to a relative swap |
| Appendix D | The Lean argument, including the eversion obstruction |

All sections, appendices, figures and references are in one source file. The [earlier drafts](archive/) include the longer failure tests and an alternative approach using the point at infinity. They are retained for the history of the argument. The current manuscript supersedes them.

## Reproduction

With Elan, Git, Python 3.9 or newer and network access for dependencies, run the following from the repository root.

```sh
make prepare-lean
make verify-lean
```

For the short statement check, use `make check-statement` after preparing the dependencies.

The verifier recompiles both local Lean libraries and the required Sphere Eversion sources in a temporary directory, checks the requested axiom reports and runs Lean’s fresh kernel replay.

Compile the paper with Tectonic using `make paper`, or select XeLaTeX in Overleaf. The vector figures are drawn by TikZ in the document. There is no separate bibliography file.

See [the check descriptions](checks/README.md) for their assumptions. Run `make check` for the exact algebra checks, which use Python 3.9 or later and the standard library. The names C6–C7, A1 and B2–B3 in their output refer to the [archived detailed notes](archive/v3/notes.pdf). These checks take the geometry as input.

For the full pinned Lean build, follow [formal/README.md](formal/README.md). For the local model alone, see [lean/README.md](lean/README.md). The declaration `marked_comparison` in [MarkedComparison.lean](lean/MarkedComparison.lean) collects the conclusions of the local model. The repository includes source digests and the output from compiling and replaying the proofs. Use `make relations` for the separate standard-library check of the algebra.
