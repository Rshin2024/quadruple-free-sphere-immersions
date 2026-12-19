import TubeMeridian

/-!
# Joint smoothness of the explicit profiles with varying widths and radii

The parameters may vary independently with time. Work at admissible
parameters, using the overlapping formulas on the straight part of the
meridian. The neck cutoff is used before evaluating a square root at the
back pole. At the front pole the Cartesian graph uses the squared norm.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedRound (step interpolate arg axial radial depth foot radius model Sizes)
open MarkedBendBridge (rearRadius cylinder cut_lt_cylinder rear_cylindrical elbowRadius
  elbowStation elbow_smooth)
open MarkedTips (cut)

namespace Vary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {L η ρ D r q a b f g : E → ℝ} {j R : ℝ}

theorem mix_at (hr : ContDiffAt ℝ ∞ r p) (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => mix (r z) (f z) (g z)) p :=
  ((contDiffAt_const.sub hr).mul hf).add (hr.mul hg)

theorem step_at (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hr : ContDiffAt ℝ ∞ r p) (hab : a p < b p) :
    ContDiffAt ℝ ∞ (fun z => step (a z) (b z) (r z)) p :=
  Real.smoothTransition.contDiff.comp_contDiffAt p
    ((hr.sub ha).div (hb.sub ha) (sub_pos.mpr hab).ne')

theorem rear_at (hρ : ContDiffAt ℝ ∞ ρ p) (hη : ContDiffAt ℝ ∞ η p)
    (hq : ContDiffAt ℝ ∞ q p) (h1 : 0 < ρ p) (h2 : 0 < η p) (h3 : -ρ p < q p) :
    ContDiffAt ℝ ∞ (fun z => rearRadius (ρ z) (η z) (q z)) p := by
  have hc : ContDiffAt ℝ ∞ (fun z => cut (ρ z) (η z)) p :=
    hρ.sub ((contDiffAt_const.mul (hη.pow 2)).div hρ h1.ne')
  have hd : ContDiffAt ℝ ∞ (fun z => cylinder (ρ z) (η z)) p :=
    hρ.sub ((hη.pow 2).div hρ h1.ne')
  have h := cut_lt_cylinder h1 h2
  rcases lt_or_ge (q p) (ρ p) with hq'|hq'
  · have hh : 0 < ρ p^2 - q p^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hq') (show 0 < ρ p + q p by linarith)]
    have hw : ContDiffAt ℝ ∞ (fun z => MarkedBendBridge.weight (ρ z) (η z) (q z)) p :=
      MarkedBend.Cutoff.smooth.comp_contDiffAt p
        ((hq.sub hc).div (hd.sub hc) (sub_pos.mpr h.1).ne')
    exact mix_at hw (((hρ.pow 2).sub (hq.pow 2)).sqrt hh.ne') hη
  apply hη.congr_of_eventuallyEq
  have ht := (hq.continuousAt.sub hd.continuousAt).eventually
    (lt_mem_nhds (sub_pos.mpr (h.2.trans_le hq')))
  filter_upwards [ht,hρ.continuousAt.eventually (lt_mem_nhds h1),
    hη.continuousAt.eventually (lt_mem_nhds h2)] with z hz hz1 hz2
  exact rear_cylindrical hz1 hz2 (sub_pos.mp hz).le

theorem elbow_axial (d w v : ℝ) : elbowStation (d/20) w v = d + w * elbowStation 0 1 v := by
  unfold elbowStation
  ring

theorem elbow_radial (w v : ℝ) : elbowRadius w v = w * elbowRadius 1 v := by
  unfold elbowRadius
  ring

theorem arg_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (j : ℝ)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => arg (η z) j (r z)) p :=
  (hr.sub contDiffAt_const).div hη h.ne'

theorem axial_at (hη : ContDiffAt ℝ ∞ η p) (hD : ContDiffAt ℝ ∞ D p)
    (hr : ContDiffAt ℝ ∞ r p) (j : ℝ) (h : 0 < η p) :
    ContDiffAt ℝ ∞ (fun z => axial (η z) j (D z) (r z)) p := by
  simp_rw [axial,elbow_axial]
  exact hD.add (hη.mul ((elbow_smooth 0 1).2.comp_contDiffAt p (arg_at hη hr j h)))

theorem radial_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (j : ℝ)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => radial (η z) j (r z)) p := by
  have he (z : E) : radial (η z) j (r z) = η z * elbowRadius 1 (arg (η z) j (r z)) :=
    elbow_radial _ _
  simp_rw [he]
  exact hη.mul ((elbow_smooth 0 1).1.comp_contDiffAt p (arg_at hη hr j h))

theorem foot_at (hη : ContDiffAt ℝ ∞ η p) (hr : ContDiffAt ℝ ∞ r p) (j : ℝ)
    (h : 0 < η p) : ContDiffAt ℝ ∞ (fun z => foot (η z) j (r z)) p := by
  have ht : ContDiffAt ℝ ∞ (fun z => step (j+η z) (j+2*η z) (r z)) p :=
    step_at (contDiffAt_const.add hη) (contDiffAt_const.add (contDiffAt_const.mul hη)) hr
      (by linarith)
  exact mix_at ht (radial_at hη hr j h) hr

theorem depth_at (hρ : ContDiffAt ℝ ∞ ρ p) (hη : ContDiffAt ℝ ∞ η p)
    (hD : ContDiffAt ℝ ∞ D p) (hr : ContDiffAt ℝ ∞ r p) (hr' : 0 ≤ r p)
    (h : ∀ z, Sizes (ρ z) (η z) j (D z) R) :
    ContDiffAt ℝ ∞ (fun z => depth (ρ z) (η z) j (D z) (r z)) p := by
  have ha := axial_at hη hD hr j (h p).width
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
    (hD : ContDiffAt ℝ ∞ D p) (hr : ContDiffAt ℝ ∞ r p) (hr' : 0 < r p)
    (h : ∀ z, Sizes (ρ z) (η z) j (D z) R) :
    ContDiffAt ℝ ∞ (fun z => radius (ρ z) (η z) j (D z) (r z)) p := by
  rcases lt_or_ge (r p) j with hh|hh
  · have hd := depth_at hρ hη hD hr hr'.le h
    have hl : -ρ p < depth (ρ p) (η p) j (D p) (r p) - ρ p := by
      linarith [(h p).depth_pos hr']
    have hs := rear_at hρ hη (hd.sub hρ) (h p).pos (h p).width hl
    apply hs.congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hr'),
      hr.continuousAt.eventually (gt_mem_nhds hh)] with z hz hz'
    exact (h z).before hz hz'.le
  apply (foot_at hη hr j (h p).width).congr_of_eventuallyEq
  have hn := (hr.continuousAt.sub ((hρ.div_const 2).continuousAt)).eventually
    (lt_mem_nhds (sub_pos.mpr ((h p).room.2.1.trans_le hh)))
  filter_upwards [hn] with z hz
  exact (h z).after (sub_pos.mp hz).le

end Vary
end SphereQ.Tubes
end
