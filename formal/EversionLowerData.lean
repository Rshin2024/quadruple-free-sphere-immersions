import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Oriented boundary counts in finite-dimensional spaces

For a smooth residual f with one more variable than equations, a
boundary face h=0 is counted with the sign of the derivative of (f,h).
The equivalence e fixes the common orientation convention. A change of
convention changes all signs together.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def cut (U : Set E) (f : E → Z) (g : ι → E → ℝ) :=
  {x | x ∈ U ∧ f x = 0 ∧ ∀ i, 0 ≤ g i x}

def weight (e : (Z × ℝ) ≃L[ℝ] E) (f : E → Z) (h : E → ℝ) (x : E) : ℝ :=
  (e.toContinuousLinearMap.comp ((fderiv ℝ f x).prod (fderiv ℝ h x))).det

def sign (r : ℝ) : ℤ := if 0 < r then 1 else -1

open Classical in
def charge (e : (Z × ℝ) ≃L[ℝ] E) (U : Set E) (f : E → Z) (g : ι → E → ℝ) (i : ι) : ℤ :=
  ∑ᶠ x : E, if x ∈ cut U f g ∧ g i x = 0 then sign (weight e f (g i) x) else 0

end SphereQ.Boundary
end
