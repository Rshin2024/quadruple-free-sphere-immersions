import Ortho
import Spin
import MountFrame

/-!
# Smooth paths of invertible linear maps with equal determinant signs

Reduce the relative map to a rotation by ordered Gram-Schmidt. A
quaternion representative can be chosen with nonnegative scalar
coordinate. Its segment to the identity misses zero. The polynomial
spin formula stays invertible on that segment without normalization.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace NNReal
namespace SphereQ.Rooms
open WallSwitch (Ambient)
abbrev Lin := Y →L[ℝ] Y
abbrev Iso := Y ≃L[ℝ] Y
abbrev Spatial := ℝ → Y → Y

open Orthogonalize (qr qr_rot interpolate_pos injective_of_pos)

variable {A B : Mat} {q : W}

theorem spin_choice (h : Rot A) : ∃ q : W, 0 ≤ q 0 ∧ q ≠ 0 ∧ spin q = A := by
  obtain ⟨q,hq,he⟩ := spin_surjective h
  have hn := norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)
  rcases le_total 0 (q 0) with h|h
  · exact ⟨q,h,hn,he⟩
  exact ⟨-q,neg_nonneg.mpr h,neg_ne_zero.mpr hn,(spin_neg _).trans he⟩

theorem spin_segment (h0 : 0 ≤ q 0) (hn : q ≠ 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1-s) • q + s • identitySpin ≠ 0 := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h]
    simpa using hn
  intro he
  have hh := congrArg (fun x : W => x 0) he
  simp [identitySpin] at hh
  linarith [mul_nonneg (sub_nonneg.mpr hs.2) h0]

theorem rotate (h : Rot A) :
    ∃ G : ℝ → Mat, ContDiff ℝ ∞ G ∧ (∀ t, Injective (G t)) ∧
      G 0 = A ∧ G 1 = ContinuousLinearMap.id ℝ V := by
  obtain ⟨q,hq,hn,he⟩ := spin_choice h
  let σ := Real.smoothTransition
  let p := fun t => (1-σ t) • q + σ t • identitySpin
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hp : ContDiff ℝ ∞ p :=
    ((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul contDiff_const)
  refine ⟨spin ∘ p,spin_smooth.comp hp,fun t =>
    spin_injective _ (spin_segment hq hn (ChartMovie.unit_step t)),?_,?_⟩
  · simp [p,σ,he]
  · simp [p,σ,spin_identity]

theorem mat_iso (M : Mat) (h : Injective M) : M.IsInvertible := by
  have hs : Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f:=M.toLinearMap)).mp h
  exact ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨h,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem positive_path (h : 0 < A.det) :
    ∃ G : ℝ → Mat, ContDiff ℝ ∞ G ∧ (∀ t, Injective (G t)) ∧
      G 0 = A ∧ G 1 = ContinuousLinearMap.id ℝ V := by
  let σ := Real.smoothTransition
  let D := fun t => (1-σ t) • A + σ t • qr A
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ D :=
    ((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul contDiff_const)
  have hi (t : ℝ) : Injective (D t) := injective_of_pos (interpolate_pos h (ChartMovie.unit_step t))
  have h₀ : D 0 = A := by
    apply ContinuousLinearMap.ext; intro v; simp [D,σ,add_apply,smul_apply]
  have h₁ : D 1 = qr A := by
    apply ContinuousLinearMap.ext; intro v; simp [D,σ,add_apply,smul_apply]
  obtain ⟨R,hR,hRi,hR₀,hR₁⟩ := rotate (qr_rot h)
  obtain ⟨M,hM⟩ := mat_iso _ (injective_of_pos (qr_rot h).2)
  let G := fun t => (R t).comp (M.symm.toContinuousLinearMap.comp (D t))
  refine ⟨G,hR.clm_comp (contDiff_const.clm_comp hd),
    fun t => (hRi t).comp (M.symm.injective.comp (hi t)),?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    simp only [G,hR₀,h₀,ContinuousLinearMap.comp_apply]
    rw [← hM]
    exact M.apply_symm_apply _
  · apply ContinuousLinearMap.ext
    intro v
    simp only [G,hR₁,h₁,ContinuousLinearMap.comp_apply]
    rw [← hM]
    exact M.symm_apply_apply _

def asMat (M : Lin) := vector.comp (M.comp coordinates)

theorem det_asMat (M : Lin) : (asMat M).det = Mount.volume M := by
  have hc (x : V) : coordinates x = (x 0,x 1,x 2) := rfl
  have hv0 (x : Y) : vector x 0 = x.1 := rfl
  have hv1 (x : Y) : vector x 1 = x.2.1 := rfl
  have hv2 (x : Y) : vector x 2 = x.2.2 := rfl
  have h₀ : coordinates (Orthogonalize.basis 0) = Mount.E₀ := by
    simp [hc,Mount.E₀]
  have h₁ : coordinates (Orthogonalize.basis 1) = Mount.E₁ := by
    simp [hc,Mount.E₁]
  have h₂ : coordinates (Orthogonalize.basis 2) = Mount.E₂ := by
    simp [hc,Mount.E₂]
  rw [Orthogonalize.det_formula]
  simp only [asMat,ContinuousLinearMap.comp_apply,h₀,h₁,h₂,Orthogonalize.volume,
    Orthogonalize.dot,Orthogonalize.wedge,Orthogonalize.triple_zero,
    Orthogonalize.triple_one,Orthogonalize.triple_two,hv0,hv1,hv2,Mount.volume,TestSpheres.det]
  ring

theorem relative_pos (M N : Iso)
    (h : 0 < Mount.volume M.toContinuousLinearMap * Mount.volume N.toContinuousLinearMap) :
    0 < (asMat (M.symm.toContinuousLinearMap.comp N.toContinuousLinearMap)).det := by
  let V := M.symm.toContinuousLinearMap.comp N.toContinuousLinearMap
  have hh : Mount.volume N.toContinuousLinearMap =
      Mount.volume M.toContinuousLinearMap * Mount.volume V := by
    change TestSpheres.det (N Mount.E₀) (N Mount.E₁) (N Mount.E₂) =
      _ * TestSpheres.det (V Mount.E₀) (V Mount.E₁) (V Mount.E₂)
    rw [← Mount.det_map]
    simp [V]
  rw [det_asMat]
  change 0 < Mount.volume V
  rw [hh,← mul_assoc] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

theorem linear_path (M N : Iso)
    (h : 0 < Mount.volume M.toContinuousLinearMap * Mount.volume N.toContinuousLinearMap) :
    ∃ G : ℝ → Lin, ContDiff ℝ ∞ G ∧ (∀ t, Injective (G t)) ∧
      G 0 = M.toContinuousLinearMap ∧ G 1 = N.toContinuousLinearMap := by
  obtain ⟨R,hR,hi,h₀,h₁⟩ := positive_path (relative_pos M N h)
  let G := fun t : ℝ =>
    M.toContinuousLinearMap.comp (coordinates.comp ((R (1-t)).comp vector))
  have hr : ContDiff ℝ ∞ (fun t : ℝ => R (1-t)) := hR.comp (contDiff_const.sub contDiff_id)
  refine ⟨G,contDiff_const.clm_comp (contDiff_const.clm_comp (hr.clm_comp contDiff_const)),
    fun t => M.injective.comp (coords_inj.comp ((hi _).comp vec_inj)),?_,?_⟩
  · apply ContinuousLinearMap.ext; intro v; simp [G,h₁]
  · apply ContinuousLinearMap.ext; intro v; simp [G,h₀,asMat]

end SphereQ.Rooms
end
