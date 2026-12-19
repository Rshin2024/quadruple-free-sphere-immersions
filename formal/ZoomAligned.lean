import ZoomKit

/-!
# Physical orientation under a common change of units

The room and pressure determinants scale cubically. The oriented
source area scales quadratically. All four physical bits and both
orientation comparisons survive positive scaling.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open WallSwitch (Ambient)
variable {u : U} {f g : Map} {F : Movie} {K N : Kit} {j k d R : Width} {M : ℝ → Kit}
  {s r t : ℝ} {a : Y}

open Mount (volume E₀ E₁ E₂ e₁ e₂)
open TestSpheres (det)

theorem zoom_velocity (h : Valid u f K) (hs : 0 < s) (i : J) :
    (K.zoom hs).velocity i = s • K.velocity i := by
  have hi : ContDiff ℝ ∞ ((K.zoom hs).tube i) := (h.smooth i).comp (dilate Section s).contDiff
  rw [Kit.velocity,axis_differential hi,
    Kit.velocity,axis_differential (h.smooth i)]
  change fderiv ℝ (K.tube i ∘ dilate Section s) (K.stop i / s,0) (1,0) = _
  rw [fderiv_comp _ ((h.smooth i).differentiable (by simp) _) (dilate Section s).differentiableAt,
    (dilate Section s).fderiv,ContinuousLinearMap.comp_apply,dilate_apply,dilate_apply]
  rw [show s • ((K.stop i/s,0):Section) = (K.stop i,0) by
    exact Prod.ext (mul_div_cancel₀ _ hs.ne') (smul_zero _)]
  rw [map_smul]

theorem dilate_jac (s : ℝ) : jac (dilate P s) = s^2 := by
  simp [jac,dilate_apply,e₁,e₂,sq]

theorem zoom_polar (h : Valid u f K) (hs : 0 < s) (i : J) :
    polar ((K.zoom hs).foot i) 0 = polar (K.foot i) 0 * s^2 := by
  change polar (K.foot i ∘ dilate P s) 0 = _
  rw [polar_comp (h.smooth_foot i) (dilate P s).contDiff.contDiffAt,
    (dilate P s).fderiv,map_zero,dilate_jac]

theorem zoom_pressure (h : Valid u f K) (hf : Imm f) (hs : 0 < s) (i : J) :
    pressure f ((K.zoom hs).foot i) 0 ((K.zoom hs).velocity i) =
      s^3 * pressure f (K.foot i) 0 (K.velocity i) := by
  rw [zoom_velocity h hs]
  change pressure f (K.foot i ∘ dilate P s) 0 _ = _
  rw [pressure_change hf (h.smooth_foot i) (dilate P s).contDiff.contDiffAt
    EventuallyEq.rfl,(dilate P s).fderiv,map_zero,dilate_jac]
  simp only [pressure,det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem zoom_bits (h : Valid u f K) (hf : Imm f) (hs : 0 < s) :
    (K.zoom hs).bits f = K.bits f := by
  funext i
  unfold Kit.bits
  have he : pressure f ((K.zoom hs).foot i) 0 ((K.zoom hs).velocity i) *
      polar ((K.zoom hs).foot i) 0 = s^5 *
        (pressure f (K.foot i) 0 (K.velocity i) * polar (K.foot i) 0) := by
    rw [zoom_pressure h hf hs,zoom_polar h hs];ring
  simp only [he,mul_pos_iff_of_pos_left (pow_pos hs 5)]

theorem zoom_handed (K : Kit) (hs : 0 < s) : handed (K.zoom hs) = handed K * s^3 := by
  change volume (fderiv ℝ (K.room.toWorld ∘ dilate Y s) 0) = _
  rw [fderiv_comp _ (K.room.smooth.differentiable (by simp) _) (dilate Y s).differentiableAt,
    (dilate Y s).fderiv,map_zero]
  have he : det (dilate Y s E₀) (dilate Y s E₁) (dilate Y s E₂) = s^3 := by
    simp [det,dilate_apply,E₀,E₁,E₂]
    ring
  exact (Mount.det_map _ (dilate Y s E₀) (dilate Y s E₁) (dilate Y s E₂)).trans
    (congrArg (fun r => handed K*r) he)

theorem Aligned.zoom (hal : Aligned f K g N) (h : Valid u f K) (h' : Valid u g N)
    (hf : Imm f) (hg : Imm g) (hs : 0 < s) : Aligned f (K.zoom hs) g (N.zoom hs) := by
  constructor
  · rw [zoom_bits h hf,zoom_bits h' hg,hal.bits]
  · rw [zoom_handed,zoom_handed,mul_mul_mul_comm]
    exact mul_pos hal.ambient (by positivity)
  intro i
  rw [zoom_polar h,zoom_polar h',mul_mul_mul_comm]
  exact mul_pos (hal.feet i) (by positivity)

theorem Aligned.recut (hal : Aligned f K g N) (h : Valid u f K) (h' : Valid u g N)
    (hd : Shorter K.stop d) (hd' : Shorter N.stop d) :
    Aligned f (K.recut d) g (N.recut d) :=
  ⟨(recut_bits h hd).trans (hal.bits.trans (recut_bits h' hd').symm),hal.ambient,hal.feet⟩

end SphereQ.Attachments
end
