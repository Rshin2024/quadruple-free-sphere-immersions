import SphereMaps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Algebra of a ruled fourfold halfway surface

Use the n = 2 ruled cylinder of A. Bednorz and W. Bednorz,
*Analytic sphere eversion using ruled surfaces*, equation (1),
https://arxiv.org/abs/1711.10466. The transverse time term here is
added in just the vertical coordinate. The three distinct-preimage
test and the differential calculation are direct.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin

variable {t : ℝ} {p q r X : Y}

def radiusSq (p : Y) := p.1^2 + p.2.1^2

def Cylinder (p : Y) : Prop := radiusSq p = 1

/-- The coordinates are u, v, h, in that order. -/
def ruled (t : ℝ) (p : Y) : Y :=
  ((1-p.2.2)*p.1, (1+p.2.2)*p.2.1, (2*p.1*p.2.1+t)*p.2.2)

theorem ruled_smooth : ContDiff ℝ ∞ (uncurry ruled) := by
  unfold uncurry ruled
  fun_prop

theorem product_eq (h : ruled 0 p = X) : (1-p.2.2^2)*X.2.2 = 2*p.2.2*X.1*X.2.1 := by
  rw [← h,ruled]
  dsimp only
  ring

theorem pair_roots (hp : ruled 0 p = X) (hq : ruled 0 q = X) (hn : X.2.2 ≠ 0) :
    p.2.2 = q.2.2 ∨ p.2.2*q.2.2 = -1 := by
  have h : ((q.2.2-p.2.2)*(1+p.2.2*q.2.2))*X.2.2 = 0 := by
    linear_combination q.2.2 * product_eq hp - p.2.2 * product_eq hq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn) with h|h
  · exact Or.inl (sub_eq_zero.mp h).symm
  exact Or.inr (by linarith)

theorem nonzero_coords (hp : ruled 0 p = X) (hn : X.2.2 ≠ 0) :
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := by
  rw [← hp,ruled] at hn
  simp at hn
  tauto

theorem same_height (hp : ruled 0 p = X) (hq : ruled 0 q = X)
    (hn : X.2.2 ≠ 0) (he : p.2.2 = q.2.2) : p = q := by
  have h := hp.trans hq.symm
  obtain ⟨h₁,h₂,h₃⟩ := nonzero_coords hq hn
  simp only [ruled,Prod.mk.injEq,he,add_zero] at h
  have heq : p.1*p.2.1 = q.1*q.2.1 := by
    linarith [(mul_right_cancel₀ h₃ h.2.2)]
  rcases eq_or_ne q.2.2 1 with hv|hv
  · have h' := mul_left_cancel₀ (show 1+q.2.2 ≠ 0 by linarith) h.2.1
    rw [h'] at heq
    exact Prod.ext (mul_right_cancel₀ h₂ heq) (Prod.ext h' he)
  have h' := mul_left_cancel₀ (sub_ne_zero.mpr hv.symm) h.1
  rw [h'] at heq
  exact Prod.ext h' (Prod.ext (mul_left_cancel₀ h₁ heq) he)

theorem zero_level (hp : ruled 0 p = X) (hz : X.2.2 = 0) :
    p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0 := by
  rw [← hp,ruled] at hz
  simp at hz
  tauto

theorem same_second (hp : ruled 0 p = X) (hq : ruled 0 q = X)
    (hz : X.2.2 = 0) (hx : X.1 = 0) (hy : X.2.1 ≠ 0)
    (he : p.2.1 = q.2.1) : p = q := by
  have h {u : Y} (hu : ruled 0 u = X) : u.1 = 0 ∧ u.2.1 ≠ 0 := by
    have hh : u.2.1 ≠ 0 := by intro h; simp [← hu,ruled,h] at hy
    refine ⟨?_,hh⟩
    rcases zero_level hu hz with h|h|h
    · exact h
    · exact (hh h).elim
    simpa [← hu,ruled,h] using hx
  have ha : (1+p.2.2)*p.2.1 = (1+q.2.2)*q.2.1 :=
    congrArg (fun X : Y => X.2.1) (hp.trans hq.symm)
  rw [he] at ha
  exact Prod.ext ((h hp).1.trans (h hq).1.symm)
    (Prod.ext he (add_left_cancel (mul_right_cancel₀ (h hq).2 ha)))

theorem same_first (hp : ruled 0 p = X) (hq : ruled 0 q = X)
    (hz : X.2.2 = 0) (hx : X.1 ≠ 0) (hy : X.2.1 = 0)
    (he : p.1 = q.1) : p = q := by
  have h {u : Y} (hu : ruled 0 u = X) : u.2.1 = 0 ∧ u.1 ≠ 0 := by
    have hh : u.1 ≠ 0 := by intro h; simp [← hu,ruled,h] at hx
    refine ⟨?_,hh⟩
    rcases zero_level hu hz with h|h|h
    · exact (hh h).elim
    · exact h
    simpa [← hu,ruled,h] using hy
  have ha : (1-p.2.2)*p.1 = (1-q.2.2)*q.1 := congrArg Prod.fst (hp.trans hq.symm)
  rw [he] at ha
  exact Prod.ext he (Prod.ext ((h hp).1.trans (h hq).1.symm)
    (sub_right_inj.mp (mul_right_cancel₀ (h hq).2 ha)))

theorem triple_origin (hp : Cylinder p) (hq : Cylinder q) (hr : Cylinder r)
    (e₁ : ruled 0 p = X) (e₂ : ruled 0 q = X) (e₃ : ruled 0 r = X)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : X = 0 := by
  by_cases hz : X.2.2 = 0
  · by_cases hx : X.1 = 0
    · by_cases hy : X.2.1 = 0
      · exact Prod.ext hx (Prod.ext hy hz)
      have h {u : Y} (hu : Cylinder u) (he : ruled 0 u = X) : u.2.1^2 = 1 := by
        have h0 : u.1 = 0 := by
          rcases zero_level he hz with h|h|h
          · exact h
          · simp [← he,ruled,h] at hy
          simpa [← he,ruled,h] using hx
        simpa [Cylinder,radiusSq,h0] using hu
      have h₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp ((h hq e₂).trans (h hp e₁).symm)).resolve_left
        (fun he => hpq (same_second e₁ e₂ hz hx hy he.symm))
      have h₃ := (sq_eq_sq_iff_eq_or_eq_neg.mp ((h hr e₃).trans (h hp e₁).symm)).resolve_left
        (fun he => hpr (same_second e₁ e₃ hz hx hy he.symm))
      exact (hqr (same_second e₂ e₃ hz hx hy (h₂.trans h₃.symm))).elim
    by_cases hy : X.2.1 = 0
    · have h {u : Y} (hu : Cylinder u) (he : ruled 0 u = X) : u.1^2 = 1 := by
        have h0 : u.2.1 = 0 := by
          rcases zero_level he hz with h|h|h
          · simp [← he,ruled,h] at hx
          · exact h
          simpa [← he,ruled,h] using hy
        simpa [Cylinder,radiusSq,h0] using hu
      have h₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp ((h hq e₂).trans (h hp e₁).symm)).resolve_left
        (fun he => hpq (same_first e₁ e₂ hz hx hy he.symm))
      have h₃ := (sq_eq_sq_iff_eq_or_eq_neg.mp ((h hr e₃).trans (h hp e₁).symm)).resolve_left
        (fun he => hpr (same_first e₁ e₃ hz hx hy he.symm))
      exact (hqr (same_first e₂ e₃ hz hx hy (h₂.trans h₃.symm))).elim
    have h {u : Y} (he : ruled 0 u = X) : u = X := by
      rcases zero_level he hz with h|h|h
      · simp [← he,ruled,h] at hx
      · simp [← he,ruled,h] at hy
      rw [← he]
      simp [ruled,h]
      exact Prod.ext rfl (Prod.ext rfl h)
    exact (hpq ((h e₁).trans (h e₂).symm)).elim
  have h₂ := (pair_roots e₁ e₂ hz).resolve_left (fun h => hpq (same_height e₁ e₂ hz h))
  have h₃ := (pair_roots e₁ e₃ hz).resolve_left (fun h => hpr (same_height e₁ e₃ hz h))
  exact (hqr (same_height e₂ e₃ hz
    (mul_left_cancel₀ (nonzero_coords e₁ hz).2.2 (h₂.trans h₃.symm)))).elim

def middlePoints : Fin 4 → Y := ![(1,0,1),(-1,0,1),(0,1,-1),(0,-1,-1)]

theorem origin_iff (hp : Cylinder p) : ruled 0 p = 0 ↔ ∃ i, p = middlePoints i := by
  constructor
  · intro h
    have hx : (1-p.2.2)*p.1 = 0 := congrArg Prod.fst h
    have hy : (1+p.2.2)*p.2.1 = 0 := congrArg (fun X : Y => X.2.1) h
    unfold Cylinder radiusSq at hp
    rcases mul_eq_zero.mp hx with h0|h0
    · have he : p.2.2 = 1 := by linarith
      have h1 := (mul_eq_zero.mp hy).resolve_left (by linarith)
      have hh : p.1^2 = 1^2 := by rw [h1] at hp;linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with k|k
      · exact ⟨0,Prod.ext k (Prod.ext h1 he)⟩
      · exact ⟨1,Prod.ext k (Prod.ext h1 he)⟩
    have hh : p.2.1^2 = 1^2 := by rw [h0] at hp;linarith
    have he : p.2.2 = -1 := by
      rcases mul_eq_zero.mp hy with h2|h2
      · linarith
      rw [h2] at hh
      norm_num at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with k|k
    · exact ⟨2,Prod.ext h0 (Prod.ext k he)⟩
    · exact ⟨3,Prod.ext h0 (Prod.ext k he)⟩
  rintro ⟨i,rfl⟩
  fin_cases i <;> norm_num [ruled,middlePoints]

end SphereQ.Morin
end
