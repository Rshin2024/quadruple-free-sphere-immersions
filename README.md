# Two classes of immersed spheres without quadruple points

[Ten-page essay](essay.pdf) · [Essay source](essay.tex) · [Full paper](paper.pdf) · [Paper source](paper.tex) · [Lean theorem](formal/SeidelBound.lean) · [Build log](formal/verification.log)

## Can there be a third class?

**No.** [Seidel’s Question 1.6](https://arxiv.org/pdf/2506.21130#page=3) asks whether there are more than two regular homotopy classes of immersed two-spheres in three-space if no point may have four distinct preimages. Double curves, triple points and tangencies are allowed.

The classical eversion obstruction of Max and Banchoff separates the outward and inward round spheres. The missing direction was the **upper bound**. Given *any three* smooth immersions satisfying the multiplicity bound, two can be deformed into one another through such immersions. Hence every immersion belongs to exactly one of the two round-sphere classes.

## What Lean establishes

[SeidelBound.lean](formal/SeidelBound.lean) derives these statements on the sphere itself. The first three need no eversion obstruction. For the definition of the objects written out directly in Lean, see [Reading.answer](checks/ReadStatement.lean).

| Declaration in SphereQ.SeidelBound | Conclusion |
| --- | --- |
| `at_most_two` | The space of path components admits an injection into the two-element type Bool. |
| `three_immersions` | Among three admissible maps, some pair is joined by a smooth quadruple-free regular homotopy. |
| `remove_even` | A regular homotopy with ordinary quadruple events and an even count has endpoints that can be joined without quadruple points. |
| `full_of_eversion` | Given the classical separation theorem, the exact classification, parity criterion and sharp minimum follow. |

[Question 1.8](https://arxiv.org/pdf/2506.21130#page=4) asks whether the two-lobed example must pass through a quadruple point to reach an embedding. Section 9 gives a negative answer by constructing a path with even count and applying the sufficiency theorem. The identification of the example and the construction of this path are geometric arguments in the paper. They are outside the scope of the upper-bound certificate.

This branch is an AI-assisted research snapshot. It contains the exact source files used for the upper-bound check, independently of subsequent work on the remaining formalization. It makes no claim of independent peer review. See the [formalization guide](formal/README.md) for the hypotheses, definitions and replay instructions.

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
| Appendix C | The obstruction to a relative swap and the scope of the formal calculation |

All sections, appendices, figures and references are in one source file. The [earlier drafts](archive/) include the longer failure tests and an alternative approach using the point at infinity. They are retained for the history of the argument. The current manuscript supersedes them.

## Reproduction

Compile the two standalone documents with Tectonic using `make paper` and `make essay`, or select XeLaTeX in Overleaf. The vector figures are drawn by TikZ in the document. There is no separate bibliography file.

See [the check descriptions](checks/README.md) for their assumptions. Run `make check` for the exact algebra checks, which use Python 3.9 or later and the standard library. The names C6–C7, A1 and B2–B3 in their output refer to the [archived detailed notes](archive/v3/notes.pdf). These checks take the geometry as input.

For the full pinned Lean build, follow [formal/README.md](formal/README.md). For the local model alone, see [lean/README.md](lean/README.md). The local entry point is [MarkedComparison.lean](lean/MarkedComparison.lean). The repository includes source digests and the output from compiling and replaying the proofs. Use `make relations` for the separate standard-library check of the algebra.
