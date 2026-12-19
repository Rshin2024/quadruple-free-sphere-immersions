import Tube
/-! # Joint smoothness when the longitudinal and source cut positions vary -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedRound (step interpolate arg axial radial depth foot radius model Sizes)
open MarkedBendBridge (rearRadius cylinder cut_lt_cylinder rear_cylindrical elbowRadius
  elbowStation elbow_smooth)
open MarkedTips (cut)

namespace Adjust
open Vary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {L η ρ D r q a b f g : E → ℝ} {j : E → ℝ} {R : ℝ}

theorem arg_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (hj : ContDiffAt ℝ ∞ j p)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => arg (η z) (j z) (r z)) p :=
  (hr.sub hj).div hη h.ne'

theorem axial_at (hη : ContDiffAt ℝ ∞ η p) (hD : ContDiffAt ℝ ∞ D p)
    (hr : ContDiffAt ℝ ∞ r p) (hj : ContDiffAt ℝ ∞ j p) (h : 0 < η p) :
    ContDiffAt ℝ ∞ (fun z => axial (η z) (j z) (D z) (r z)) p := by
  simp_rw [axial,elbow_axial]
  exact hD.add (hη.mul ((elbow_smooth 0 1).2.comp_contDiffAt p (arg_at hη hr hj h)))

theorem radial_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (hj : ContDiffAt ℝ ∞ j p)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => radial (η z) (j z) (r z)) p := by
  have he (z : E) : radial (η z) (j z) (r z) = η z * elbowRadius 1 (arg (η z) (j z) (r z)) :=
    elbow_radial _ _
  simp_rw [he]
  exact hη.mul ((elbow_smooth 0 1).1.comp_contDiffAt p (arg_at hη hr hj h))

theorem foot_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (hj : ContDiffAt ℝ ∞ j p)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => foot (η z) (j z) (r z)) p := by
  have ht : ContDiffAt ℝ ∞ (fun z => step (j z+η z) (j z+2*η z) (r z)) p :=
    step_at (hj.add hη) (hj.add (contDiffAt_const.mul hη)) hr
      (by linarith)
  exact mix_at ht (radial_at hη hr hj h) hr

theorem depth_at (hρ : ContDiffAt ℝ ∞ ρ p) (hη : ContDiffAt ℝ ∞ η p)
    (hD : ContDiffAt ℝ ∞ D p) (hj : ContDiffAt ℝ ∞ j p) (hr : ContDiffAt ℝ ∞ r p) (hr' : 0 ≤ r p)
    (h : ∀ z, Sizes (ρ z) (η z) (j z) (D z) R) :
    ContDiffAt ℝ ∞ (fun z => depth (ρ z) (η z) (j z) (D z) (r z)) p := by
  have ha := axial_at hη hD hr hj (h p).width
  rcases le_or_gt (r p) (ρ p/2) with hh|hh
  · have hs : 0 < ρ p^2 - r p^2 := sub_pos.mpr
      ((sq_lt_sq₀ hr' (h p).pos.le).mpr (by linarith [(h p).pos]))
    have hcap : ContDiffAt ℝ ∞ (fun z => MarkedGraph.cap (ρ z) (r z)) p :=
      hρ.sub (((hρ.pow 2).sub (hr.pow 2)).sqrt hs.ne')
    have ht := step_at (hρ.div_const 3) (hρ.div_const 2) hr (h p).room.1
    exact mix_at ht hcap ha
  apply ha.congr_of_eventuallyEq
  have hn := (hr.continuousAt.sub ((hρ.div_const 2).continuousAt)).eventually
    (lt_mem_nhds (sub_pos.mpr hh))
  filter_upwards [hn] with z hz
  exact (h z).depth_late (sub_pos.mp hz).le

theorem radius_at (hρ : ContDiffAt ℝ ∞ ρ p) (hη : ContDiffAt ℝ ∞ η p)
    (hD : ContDiffAt ℝ ∞ D p) (hj : ContDiffAt ℝ ∞ j p) (hr : ContDiffAt ℝ ∞ r p) (hr' : 0 < r p)
    (h : ∀ z, Sizes (ρ z) (η z) (j z) (D z) R) :
    ContDiffAt ℝ ∞ (fun z => radius (ρ z) (η z) (j z) (D z) (r z)) p := by
  rcases lt_or_ge (r p) (j p) with hh|hh
  · have hd := depth_at hρ hη hD hj hr hr'.le h
    have hl : -ρ p < depth (ρ p) (η p) (j p) (D p) (r p) - ρ p := by
      linarith [(h p).depth_pos hr']
    have hs := rear_at hρ hη (hd.sub hρ) (h p).pos (h p).width hl
    apply hs.congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hr'),
      (hj.continuousAt.sub hr.continuousAt).eventually (lt_mem_nhds (sub_pos.mpr hh))] with z hz hz'
    exact (h z).before hz (sub_pos.mp hz').le
  apply (foot_at hη hr hj (h p).width).congr_of_eventuallyEq
  have hn := (hr.continuousAt.sub ((hρ.div_const 2).continuousAt)).eventually
    (lt_mem_nhds (sub_pos.mpr ((h p).room.2.1.trans_le hh)))
  filter_upwards [hn] with z hz
  exact (h z).after (sub_pos.mp hz).le

variable {v : E → P}

theorem pole_at (hρ : ContDiff ℝ ∞ ρ) (hv : ContDiff ℝ ∞ v)
    (h : ∀ z, Sizes (ρ z) (η z) (j z) (D z) R) (p : E) (hp : v p = 0) :
    ContDiffAt ℝ ∞ (fun z => revolve (model (ρ z) (η z) (j z) (D z)) (v z)) p := by
  have hs : 0 < ρ p^2 - ‖v p‖^2 := by
    rw [hp,norm_zero]
    nlinarith [(h p).pos]
  have hh : ContDiffAt ℝ ∞ (fun z => MarkedGraph.cap (ρ z) ‖v z‖) p :=
    hρ.contDiffAt.sub (((hρ.contDiffAt.pow 2).sub
      ((contDiff_norm_sq ℝ).comp hv).contDiffAt).sqrt hs.ne')
  apply (hv.contDiffAt.prodMk hh).congr_of_eventuallyEq
  have hl : 0 < ρ p/3 - ‖v p‖ := by rw [hp,norm_zero]; linarith [(h p).pos]
  have hn := ((hρ.div_const 3).continuous.continuousAt.sub hv.continuous.norm.continuousAt).eventually
    (lt_mem_nhds hl)
  filter_upwards [hn] with z hz
  have hq : ‖v z‖ ≤ ρ z/3 := (sub_pos.mp hz).le
  exact Prod.ext (radial_identity ((h z).radius_first hq)) ((h z).depth_first hq)

theorem revolve_smooth (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η)
    (hD : ContDiff ℝ ∞ D) (hj : ContDiff ℝ ∞ j) (hv : ContDiff ℝ ∞ v)
    (h : ∀ z, Sizes (ρ z) (η z) (j z) (D z) R) :
    ContDiff ℝ ∞ (fun z => revolve (model (ρ z) (η z) (j z) (D z)) (v z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : v p = 0
  · exact pole_at hρ hv h p hp
  have hr := hv.contDiffAt.norm ℝ hp
  have ht := norm_pos_iff.mpr hp
  have h1 := radius_at hρ.contDiffAt hη.contDiffAt hD.contDiffAt hj.contDiffAt hr ht h
  have h2 := depth_at hρ.contDiffAt hη.contDiffAt hD.contDiffAt hj.contDiffAt hr ht.le h
  exact ((h1.div hr ht.ne').smul hv.contDiffAt).prodMk h2

theorem section_smooth {W : E → Width} {stop join : E → J → ℝ} {rim : J → ℝ} {i : J}
    (hL : ContDiff ℝ ∞ L) (hw : ContDiff ℝ ∞ (fun z => W z i)) (hv : ContDiff ℝ ∞ v)
    (hs : ContDiff ℝ ∞ (fun z => stop z i)) (hj : ContDiff ℝ ∞ (fun z => join z i))
    (h : ∀ z, Sizes (rad (L z) i) (W z i) (join z i) (stop z i+shift (L z) i) (rim i)) :
    ContDiff ℝ ∞ (fun z => parameters (L z) (stop z) (join z) (W z) i (v z)) := by
  have hd := shift_smooth hL i
  have hm := revolve_smooth (rad_smooth hL i) hw (hs.add hd) hj hv h
  exact (hm.snd.sub hd).prodMk hm.fst

end Adjust
end SphereQ.Tubes
end
#print axioms SphereQ.Tubes.Adjust.section_smooth
