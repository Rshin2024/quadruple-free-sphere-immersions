# Regular homotopies of immersed spheres without quadruple points

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Global Lean development](formal/) · [Local model](lean/) · [Verification log](formal/verification.log)

This manuscript proposes answers to [Questions 1.6 and 1.8 of Jona Seidel](https://arxiv.org/pdf/2506.21130#page=3). The proposed classification is that immersions of the two-sphere into three-space with no quadruple points have exactly two path components. For generic endpoints, the claimed criterion is the parity of an unrestricted generic regular homotopy. The paper also identifies Seidel’s outward two-lobed sphere with the inward embedding under the restricted homotopy relation.

**Formal status.** [Seidel’s Question 1.6](https://arxiv.org/pdf/2506.21130#page=3) asks whether there can be more than two classes. [The Lean theorem](formal/QuestionOneSix.lean) proves the answer is no. It constructs two representatives covering all admissible immersions. [The upper bound on path components](formal/SphereUpper.lean) is unconditional. The published obstruction separating the two standard parametrizations is still needed for the full classification at this revision. See the [proof guide](formal/) for scope and reproducibility. The manuscript is an AI-assisted research draft pending independent review.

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

Compile the paper with Tectonic using `make paper`, or select XeLaTeX in Overleaf. The vector figures are drawn by TikZ in the document. There is no separate bibliography file.

See [the check descriptions](checks/README.md) for their assumptions. Run `make check` for the exact algebra checks, which use Python 3.9 or later and the standard library. The names C6–C7, A1 and B2–B3 in their output refer to the [archived detailed notes](archive/v3/notes.pdf). These checks take the geometry as input.

For the full pinned Lean build, follow [formal/README.md](formal/README.md). For the local model alone, see [lean/README.md](lean/README.md). The declaration `marked_comparison` in [MarkedComparison.lean](lean/MarkedComparison.lean) gives a single entry point. The repository includes source digests and the output from compiling and replaying the proofs. Use `make relations` for the separate standard-library check of the algebra.
