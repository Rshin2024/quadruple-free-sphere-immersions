import OrthoVector

/-!
# Ordered Gram-Schmidt and the straight homotopy

Use the cross product of the first two orthonormal columns for the
third. In the straight interpolation the first two columns have cross
product a positive multiple of the old one. Its scalar product with
the third column stays positive as well.
-/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ
namespace Orthogonalize


variable {a b c : V} {M : Mat} {t : ℝ}

def normalize (v : V) : V := ‖v‖⁻¹ • v

theorem normalize_eq (v : V) : normalize v = ‖v‖⁻¹ • v := rfl

def reject (a b : V) := b - ⟪normalize a,b⟫ • normalize a

def ortho (a b : V) := normalize (reject a b)

def frame (a b : V) := cols (normalize a) (ortho a b) (wedge (normalize a) (ortho a b))

def qr (M : Mat) := frame (M (basis 0)) (M (basis 1))

theorem normalize_unit (ha : a ≠ 0) : ⟪normalize a,normalize a⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,normalize,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha),one_pow]

theorem reject_orthogonal (ha : a ≠ 0) (b : V) : ⟪normalize a,reject a b⟫ = 0 := by
  rw [reject,inner_sub_right,inner_smul_right,normalize_unit ha,mul_one,sub_self]

theorem ortho_zero (ha : a ≠ 0) (b : V) : ⟪normalize a,ortho a b⟫ = 0 := by
  rw [ortho,normalize_eq (reject a b),inner_smul_right,reject_orthogonal ha,mul_zero]

theorem wedge_reject (a b : V) : wedge a (reject a b) = wedge a b := by
  have h (u : V) : wedge a (-u) = -wedge a u := by
    simpa using wedge_smul_right (-1) a u
  rw [reject,sub_eq_add_neg,wedge_add_right,h,wedge_smul_right,normalize_eq a,
    wedge_smul_right,wedge_self,smul_zero,smul_zero,neg_zero,add_zero]

theorem first_ne (h : 0 < volume a b c) : a ≠ 0 := by
  intro h0
  simp [h0,volume] at h

theorem reject_ne (h : 0 < volume a b c) : reject a b ≠ 0 := by
  intro h0
  rw [volume,← wedge_reject,h0,wedge_zero,inner_zero_left] at h
  exact lt_irrefl _ h

theorem ortho_rot (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hab : ⟪a,b⟫ = 0) :
    Rot (cols a b (wedge a b)) := by
  have hc : ⟪wedge a b,wedge a b⟫ = 1 := by rw [wedge_sq,ha,hb,hab];norm_num
  have hba : ⟪b,a⟫ = 0 := by rwa [real_inner_comm]
  refine ⟨?_,?_⟩
  · intro u v
    rw [cols_apply,cols_apply,dot u v]
    simp only [inner_add_left,inner_add_right,inner_smul_right, real_inner_smul_left,
      ha,hb,hc,hab,hba,wedge_left,wedge_right,left_wedge,right_wedge]
    ring
  · rw [det_cols,volume,hc]; exact zero_lt_one

theorem frame_rot (h : 0 < volume a b c) : Rot (frame a b) :=
  ortho_rot (normalize_unit (first_ne h)) (normalize_unit (reject_ne h)) (ortho_zero (first_ne h) b)

theorem qr_rot (h : 0 < M.det) : Rot (qr M) :=
  frame_rot ((det_formula M) ▸ h : 0 < volume (M (basis 0)) (M (basis 1)) (M (basis 2)))

def mix (t : ℝ) (v w : V) := (1-t) • v + t • w
def weight (t : ℝ) (v : V) := (1-t) + t*‖v‖⁻¹

theorem mix_pos (ht : t ∈ Icc (0:ℝ) 1) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < (1-t)*u + t*v := by
  rcases ht.2.eq_or_lt with hh|hh
  · rw [hh]; linarith
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh) hu) (mul_nonneg ht.1 hv.le)

theorem weight_pos (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≠ 0) : 0 < weight t a := by
  simpa only [weight,mul_one] using mix_pos ht zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr ha))

theorem mix_first (t : ℝ) (a : V) :
    mix t a (normalize a) = weight t a • a := by
  rw [mix,normalize,smul_smul,weight,add_smul]

theorem wedge_ortho (a b : V) :
    wedge (normalize a) (ortho a b) =
      (‖a‖⁻¹ * ‖reject a b‖⁻¹) • wedge a b := by
  rw [ortho,normalize_eq a,normalize_eq (reject a b),wedge_smul_left,wedge_smul_right,
    wedge_reject,smul_smul]

theorem wedge_mix (t : ℝ) (a b : V) :
    wedge (mix t a (normalize a)) (mix t b (ortho a b)) =
      (weight t a * weight t (reject a b)) • wedge a b := by
  rw [mix_first,wedge_smul_left,mix,wedge_add_right,wedge_smul_right,wedge_smul_right,
    ortho,normalize,wedge_smul_right,wedge_reject,smul_smul,← add_smul,smul_smul]
  rfl

theorem volume_mix (h : 0 < volume a b c) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < volume (mix t a (normalize a)) (mix t b (ortho a b))
      (mix t c (wedge (normalize a) (ortho a b))) := by
  have ha := first_ne h
  have hb := reject_ne h
  have hw : wedge a b ≠ 0 := by
    intro hh
    simp [volume,hh] at h
  rw [volume,wedge_mix,real_inner_smul_left,mix,inner_add_right,inner_smul_right,
    inner_smul_right,wedge_ortho,inner_smul_right,real_inner_self_eq_norm_sq]
  refine mul_pos (mul_pos (weight_pos ht ha) (weight_pos ht hb)) (mix_pos ht h ?_)
  exact mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha))
      (inv_pos.mpr (norm_pos_iff.mpr hb))) (sq_pos_of_pos (norm_pos_iff.mpr hw))

theorem interpolate_pos (h : 0 < M.det) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < ((1-t) • M + t • qr M).det := by
  rw [det_formula] at h ⊢
  simp only [add_apply,smul_apply,qr,frame,
    cols_zero,cols_one,cols_two]
  exact volume_mix h ht

end Orthogonalize
end SphereQ
end
