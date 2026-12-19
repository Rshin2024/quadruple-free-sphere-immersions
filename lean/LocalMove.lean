import Graph
import Clearance
import Mathlib.Data.Fintype.Card

/-!
This file assembles the pointwise part of the direct comparison. It uses
the explicit scalar meridian relations in Graph.lean and the exterior
piece estimates in Clearance.lean. It proves a statement about arbitrary
real coordinates, not just sampled points. Smooth support and global
transport are NOT asserted here.
-/
noncomputable section
namespace FixedFoot
open MarkedGraph MarkedClearance

/-- Strengthen Stage by the upper depth bound *on the input data*, not on
intermediate interpolates. The graph radial coordinate t is also the
interpolation parameter along the meridian, and τ the time parameter. -/
inductive Motion (ρ s : ℝ) : (ℝ → ℝ → Prop) → Prop
  | moving (c : Cutoff) {r : ℝ} (hr : ρ ≤ 2*r) (hs : 0 ≤ s)
      (hc : ∀ Q ≥ 0, 0 ≤ c.ψ Q) : Motion ρ s (graph c r s)
  | rounding (c : Cutoff) (A : Tip ρ) {r τ : ℝ} (hr : ρ ≤ 2*r)
      (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
      (hc : ∀ Q ≥ 0, 0 ≤ c.ψ Q) (hA : ∀ t ≥ 0, A.depth t ≤ s) :
      Motion ρ s (rounded c r s τ A)

variable {L ρ r s Q x y z t ε : ℝ} {P P₁ P₂ P₃ : ℝ → ℝ → Prop}

theorem Motion.stage (h : Motion ρ s P) : Stage ρ P := by
  cases h with
  | moving c hr hs _ => exact .moving c hr hs
  | rounding c A hr hs hτ hτ' _ _ => exact .rounding c A hr hs hτ hτ'

theorem depth_upper (c : Cutoff) (hs : 0 ≤ s) (hc : ∀ q ≥ 0, 0 ≤ c.ψ q)
    (hQ : 0 ≤ Q) : graphDepth c r s Q ≤ s :=
  sub_le_self _ (mul_nonneg hs (hc _ (div_nonneg hQ (sq_nonneg _))))

theorem Motion.box (h : Motion ρ s P) (hρ : 0 < ρ)
    (hQ : 0 ≤ Q) (inc : P (s-x) Q) : 0 ≤ x ∧ x ≤ s := by
  have hi := nonnegative hρ h.stage hQ inc
  refine ⟨?_, sub_nonneg.mp hi⟩
  cases h with
  | @moving c r hr hs hc =>
    have h := depth_upper (r := r) c hs hc hQ
    unfold graph at inc
    rw [← inc] at h
    linarith
  | @rounding c A r τ hr hs hτ hτ' hc hA =>
    obtain ⟨u, hu, hw, _⟩ := inc
    unfold mix at hw
    have h := depth_upper (r := r) c hs hc (sq_nonneg u)
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hτ'),
              mul_le_mul_of_nonneg_left (hA u hu) hτ]

/-- The bubble, the flared exit, the outer bend and the fourth foot
cannot meet all three retained patches, throughout the extraction. -/
theorem no_common_point (hL : 0 < L) (hs : s ≤ L)
    (he : 0 ≤ ε) (he' : ε ≤ L/1000000)
    (h₁ : Motion (L/100) s P₁) (h₂ : Motion (L/100) s P₂)
    (h₃ : Motion (L/100) s P₃)
    (ht : Triple P₁ P₂ P₃ (s-x) (s-y) (s-z)) :
    ¬ Fourth L s (L/10000) ε x y z := by
  have hρ : 0 < L/100 := by linarith
  obtain ⟨hx, hx'⟩ := h₁.box hρ (add_nonneg (sq_nonneg _) (sq_nonneg _)) ht.1
  obtain ⟨hy, hy'⟩ := h₂.box hρ (add_nonneg (sq_nonneg _) (sq_nonneg _)) ht.2.1
  obtain ⟨hz, hz'⟩ := h₃.box hρ (add_nonneg (sq_nonneg _) (sq_nonneg _)) ht.2.2
  apply no_fourth hL (by linarith) he (by linarith) (by linarith) hs
    hx hy hz hx' hy' hz'
  intro hsmall
  exact isolated hρ h₁.stage h₂.stage h₃.stage ht (by nlinarith [sq_nonneg L])

abbrev Point := ℝ × ℝ × ℝ

def Covers (L s ε : ℝ) (P₁ P₂ P₃ : ℝ → ℝ → Prop) (x y z : ℝ) : Fin 4 → Prop
  | 0 => P₁ (s-x) ((s-y)^2+(s-z)^2)
  | 1 => P₂ (s-y) ((s-x)^2+(s-z)^2)
  | 2 => P₃ (s-z) ((s-x)^2+(s-y)^2)
  | 3 => Fourth L s (L/10000) ε x y z

/-- Four preimages in the union of the four chart patches are impossible,
assuming the injectivity of each patch on its own and the stated coordinate
enclosures. Labels describe source disks, not connected components of a
multiple point set. -/
theorem no_four_preimages {A : Type*} (sheet : A → Fin 4) (f : A → Point)
    (hL : 0 < L) (hs : s ≤ L) (he : 0 ≤ ε) (he' : ε ≤ L/1000000)
    (h₁ : Motion (L/100) s P₁) (h₂ : Motion (L/100) s P₂)
    (h₃ : Motion (L/100) s P₃)
    (inj : ∀ a b, sheet a = sheet b → f a = f b → a = b)
    (pos : ∀ a, Covers L s ε P₁ P₂ P₃ (f a).1 (f a).2.1 (f a).2.2 (sheet a))
    (points : Fin 4 → A) (diff : Function.Injective points) :
    ¬ ∀ i, f (points i) = (x,y,z) := by
  intro const
  have labels : Function.Injective (sheet ∘ points) := by
    intro i j h
    exact diff (inj _ _ h ((const i).trans (const j).symm))
  have onto : Function.Surjective (sheet ∘ points) :=
    Finite.surjective_of_injective labels
  have allC : ∀ j, Covers L s ε P₁ P₂ P₃ x y z j := by
    intro j
    obtain ⟨i, hi⟩ := onto j
    have hh := pos (points i)
    rw [const i] at hh
    exact hi ▸ hh
  exact no_common_point hL hs he he' h₁ h₂ h₃
    (x := x) (y := y) (z := z) ⟨allC 0, allC 1, allC 2⟩ (allC 3)

end FixedFoot
#print axioms FixedFoot.no_four_preimages
