import FingerOrientationProjection

/-!
# Geometric meaning of the pole bit

At the pole the radial vector points back along the straight axis.
The two tangent columns are precisely the images of the ordered
transverse coordinates. Thus the sign is strict and can equally
be measured using the outward radial vector of the original sphere.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Attachments (Side pressure polar)
open SphereQ.Convert (eventBits calibration eventNormal)
open Tubes (Section)
open Mount (e₁ e₂)
open TestSpheres (det orientation)

variable {u : U} {f : SphereQ.Map} {K : Data u f} {τ : GP.Tilt}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

open MarkedProfile (Profile revolve)

theorem Shape.pole_jacobian (K : Shape) (v : P) :
    fderiv ℝ K.initial 0 v = (0,v) := by
  let m := cap K.radius K.width K.elbow K.stop
  have hm : Profile m (K.radius/4) K.rim := K.sizes.round.profile
  have hd := ((hm.smooth (p:=(0:P)) (by simpa using K.rpos.le)).differentiableAt
    (by simp)).hasFDerivAt
  have hh := (hd.snd.sub_const K.radius).prodMk hd.fst
  have he : fderiv ℝ K.initial 0 =
      ((ContinuousLinearMap.snd ℝ P ℝ).comp (fderiv ℝ (revolve m) 0)).prod
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (fderiv ℝ (revolve m) 0)) := hh.fderiv
  rw [he,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hm.pole_deriv]
  rfl

namespace Data

variable {T : Section ≃L[ℝ] Y}

theorem pole_germ
    (he : ∀ z : Section, z.1^2 + ‖z.2‖^2 < K.reserve^2 → K.tube z = K.tube 0 + T z) :
    K.bubble ∘ K.foot =ᶠ[𝓝 (0:P)] fun p => K.tube 0 + T (K.initial p) := by
  have hi : ContDiffAt ℝ ∞ K.initial (0:P) :=
    (K.toShape.constant_shell.smooth 0 0 K.zero_mem.le).comp 0
      (f:=Prod.mk (0:ℝ)) (contDiffAt_const.prodMk contDiffAt_id)
  have ha : (K.initial 0).1 < 8*K.toShape.h := by
    rw [K.toShape.initial_zero]
    change -K.radius < _
    linarith [K.toShape.hpos,K.toShape.positive]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds K.zero_mem),
    hi.continuousAt.fst.eventually (gt_mem_nhds ha)] with p hp hq
  rw [comp_apply,bubble,K.on_foot _ _ hp]
  exact he _ ((K.toShape.constant_shell.image 0 p hp.le).early hq.le)

theorem pole_frame
    (he : ∀ z : Section, z.1^2 + ‖z.2‖^2 < K.reserve^2 → K.tube z = K.tube 0 + T z) :
    Sleeves.columns K.axisVector (fderiv ℝ (K.bubble ∘ K.foot) 0) = T.toContinuousLinearMap := by
  have hi : ContDiffAt ℝ ∞ K.initial (0:P) :=
    (K.toShape.constant_shell.smooth 0 0 K.zero_mem.le).comp 0
      (f:=Prod.mk (0:ℝ)) (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (T.hasFDerivAt.comp 0 (hi.differentiableAt (by simp)).hasFDerivAt).const_add
    (K.tube 0)
  simp only [comp_apply] at hd
  apply ContinuousLinearMap.ext
  rintro ⟨s,p⟩
  rw [Sleeves.columns_apply,axisVector_eq he,(pole_germ he).fderiv_eq,hd.fderiv,
    ContinuousLinearMap.comp_apply,K.toShape.pole_jacobian]
  change s • T (1,0) + T (0,p) = T (s,p)
  rw [← map_smul,← map_add]
  simp

theorem bubble_pressure_ne (h : Round K) : pressure K.bubble K.foot 0 K.axisVector ≠ 0 := by
  obtain ⟨T,_,he⟩ := h
  apply Attachments.nonzero_of_rank
  rw [pole_frame he]
  exact T.injective

theorem radial_vector (h : Round K) :
    K.bubble (K.foot 0) - K.tube 0 = -K.radius • K.axisVector := by
  obtain ⟨T,_,he⟩ := h
  have hh := (pole_germ he).self_of_nhds
  simp only [comp_apply,K.toShape.initial_zero] at hh
  rw [hh,add_sub_cancel_left,axisVector_eq he,← map_smul]
  simp

theorem radial_sign (h : Round K) :
    0 < orientation K.bubbleBit *
      pressure K.bubble K.foot 0 (K.bubble (K.foot 0) - K.tube 0) * polar K.foot 0 := by
  have hs : Side K.bubble K.foot 0 K.axisVector K.bubbleBit := by
    have hn := mul_ne_zero (bubble_pressure_ne h) K.polar_ne
    unfold Side bubbleBit
    by_cases h' : 0 < pressure K.bubble K.foot 0 K.axisVector * polar K.foot 0
    · simp [h',orientation]
    simpa [h',orientation] using lt_of_le_of_ne (le_of_not_gt h') hn
  have he : pressure K.bubble K.foot 0 (K.bubble (K.foot 0) - K.tube 0) =
      -K.radius * pressure K.bubble K.foot 0 K.axisVector := by
    rw [radial_vector h]
    simp only [pressure,det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  unfold Side at hs
  linarith only [mul_pos K.toShape.positive hs]

end Data

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.radial_sign
