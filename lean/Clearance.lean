import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise exclusion checks for the fourth disk in the direct local comparison.
The hypotheses here do not say the four sheets are disjoint. They describe
explicit pieces of the fourth disk, and the box and isolation estimates for
a triple of the other three. The geometric inputs and their assembly are
specified in the accompanying text. This file does not formalize the global
classification of immersions.
-/

namespace MarkedClearance

/-- A point of the fourth disk during graph motion or rounding, in one of
four regions: the small sphere, the axial exit (including the rear blend),
the distant bent stem, or the foot / remaining sheet. We use only the first
component of the exit offset. In the last branch the unit vector has been
multiplied by √3, and so has signs ±1. -/
inductive Fourth (L s δ ε x y z : ℝ) : Prop
  | sphere (onSphere : (x-s)^2 + (y-s)^2 + (z-s)^2 = δ^2)
  | exit (q e : ℝ) (axial : δ*q ≥ δ^2 - 4*ε^2)
      (offset : e^2 ≤ 8*ε^2) (coord : x = s + q / Real.sqrt 3 + e)
  | outer (a b c : ℝ) (norm : 9*L^2 ≤ a^2+b^2+c^2)
      (hx : |x-a| ≤ 3*ε) (hy : |y-b| ≤ 3*ε) (hz : |z-c| ≤ 3*ε)
  | base (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
      (high : 19*L ≤ a*x + b*y + c*z)

/-- The footprint of the bypass cannot hit the origin. The parameter t
is the fraction of the interpolation, r is the radius on the final disk.
The cap and the plane share the same outer-rim parametrization. -/
theorem meridian_misses_zero {t u b R r z : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u)
    (hb : 0 < b) (hR : 0 < R) (pole : u = 0 → 0 < z)
    (radial : 0 < u → 0 < r) :
    (1-t)*(R*u) + t*r ≠ 0 ∨ (1-t)*b + t*z ≠ 0 := by
  rcases hu.eq_or_lt with h | h
  · right
    have hz := pole h.symm
    apply ne_of_gt
    rcases ht.eq_or_lt with h0 | hp
    · rw [← h0]; simpa using hb
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hb.le)
        (mul_pos hp hz)
  · left
    have hr := radial h
    apply ne_of_gt
    rcases ht.eq_or_lt with h0 | hp
    · rw [← h0]; simpa using mul_pos hR h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') (mul_pos hR h).le)
        (mul_pos hp hr)

/-- Quantitative clearance at the fourth exit, including the neck blend. -/
theorem exit_clearance {δ ε q e : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hsmall : 100*ε ≤ δ)
    (hq : δ*q ≥ δ^2 - 4*ε^2) (he : e^2 ≤ 8*ε^2) :
    δ/2 < q / Real.sqrt 3 + e := by
  have hq' : 99*δ/100 ≤ q := by
    apply le_of_mul_le_mul_left _ hδ
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ δ + 100*ε by linarith)]
  have he' : -3*ε ≤ e := by
    by_contra! g
    nlinarith [mul_pos (show 0 < -3*ε-e by linarith) (show 0 < 3*ε-e by linarith)]
  have hroot : Real.sqrt 3 ≤ 7/4 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hh : (δ/2 + 3*ε) < q / Real.sqrt 3 := by
    rw [lt_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ δ/2+3*ε by linarith)
    linarith
  linarith

private theorem component_small {L ε x a : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ L) (hε : 6*ε ≤ L) (h : |x-a| ≤ 3*ε) :
    a^2 ≤ (3*L/2)^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  nlinarith [mul_nonneg (show 0 ≤ 3*L/2-a by linarith) (show 0 ≤ 3*L/2+a by linarith)]

/-- If a point is on three retained patches inside the box, and is not on
any of their common loci near the mark except the mark itself, all four
pieces of the fourth disk miss the point. -/
theorem no_fourth {L s δ ε x y z : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (he : 0 ≤ ε)
    (he1 : 100*ε ≤ δ) (he2 : 6*ε ≤ L)
    (hs : s ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ s) (hy' : y ≤ s) (hz' : z ≤ s)
    (isolated : (x-s)^2 + (y-s)^2 + (z-s)^2 ≤ δ^2 →
        x=s ∧ y=s ∧ z=s) : ¬ Fourth L s δ ε x y z := by
  intro hf
  cases hf with
  | sphere h =>
    obtain ⟨rfl,rfl,rfl⟩ := isolated h.le
    simp at h; exact (sq_pos_of_pos hδ).ne h
  | exit q e hq ho hc =>
    linarith [exit_clearance hδ he he1 hq ho]
  | outer a b c h ha hb hc =>
    have h1 := component_small hx (hx'.trans hs) he2 ha
    have h2 := component_small hy (hy'.trans hs) he2 hb
    have h3 := component_small hz (hz'.trans hs) he2 hc
    nlinarith [sq_pos_of_pos hL]
  | base a b c ha hb hc h =>
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hx,
              mul_le_mul_of_nonneg_right (abs_le.mp hb).2 hy,
              mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hz]
end MarkedClearance
#print axioms MarkedClearance.no_fourth
#print axioms MarkedClearance.meridian_misses_zero
