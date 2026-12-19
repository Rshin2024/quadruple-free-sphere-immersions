import TubeSmooth

/-!
# Smooth parametrizations when the sphere radii and all widths vary

The pole calculation works directly in transverse Cartesian coordinates.
None of the positive size functions needs a locally constant germ.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedRound (depth radius model Sizes)

namespace Vary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L η ρ D : E → ℝ} {v : E → P} {j R : ℝ}

theorem pole_at (hρ : ContDiff ℝ ∞ ρ) (hv : ContDiff ℝ ∞ v)
    (h : ∀ z, Sizes (ρ z) (η z) j (D z) R) (p : E) (hp : v p = 0) :
    ContDiffAt ℝ ∞ (fun z => revolve (model (ρ z) (η z) j (D z)) (v z)) p := by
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
    (hD : ContDiff ℝ ∞ D) (hv : ContDiff ℝ ∞ v)
    (h : ∀ z, Sizes (ρ z) (η z) j (D z) R) :
    ContDiff ℝ ∞ (fun z => revolve (model (ρ z) (η z) j (D z)) (v z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : v p = 0
  · exact pole_at hρ hv h p hp
  have hr := hv.contDiffAt.norm ℝ hp
  have ht := norm_pos_iff.mpr hp
  have h1 := radius_at hρ.contDiffAt hη.contDiffAt hD.contDiffAt hr ht h
  have h2 := depth_at hρ.contDiffAt hη.contDiffAt hD.contDiffAt hr ht.le h
  exact ((h1.div hr ht.ne').smul hv.contDiffAt).prodMk h2

theorem rad_smooth (hL : ContDiff ℝ ∞ L) (i : J) :
    ContDiff ℝ ∞ (fun z => rad (L z) i) := by
  by_cases h : i = 3
  · simp only [rad,h,if_true]; exact hL.div_const _
  · simp only [rad,if_neg h]; exact hL.div_const _

theorem shift_smooth (hL : ContDiff ℝ ∞ L) (i : J) :
    ContDiff ℝ ∞ (fun z => shift (L z) i) := by
  by_cases h : i = 3
  · simp only [shift,h,if_true]; exact hL.div_const _
  · simp only [shift,if_neg h]; exact contDiff_const

theorem section_smooth {W : E → Width} {stop join rim : J → ℝ} {i : J}
    (hL : ContDiff ℝ ∞ L) (hw : ContDiff ℝ ∞ (fun z => W z i)) (hv : ContDiff ℝ ∞ v)
    (h : ∀ z, Sizes (rad (L z) i) (W z i) (join i) (stop i+shift (L z) i) (rim i)) :
    ContDiff ℝ ∞ (fun z => parameters (L z) stop join (W z) i (v z)) := by
  have hd := shift_smooth hL i
  have hm := revolve_smooth (rad_smooth hL i) hw
    ((contDiff_const (c:=stop i)).add hd) hv h
  exact (hm.snd.sub hd).prodMk hm.fst

end Vary

/-- Bending the moving meridian through the moving solids. Time is
retimed through a smooth interval-valued map, so all hypotheses on the
geometry are required only on the compact time interval. -/
theorem varying_disk {F : Movie} {u : U} {L : ℝ} (D : Data F u L)
    {s l : ℝ → ℝ} {W : ℝ → Width}
    (hs : ContDiff ℝ ∞ s) (hl : ContDiff ℝ ∞ l) (hw : ∀ i, ContDiff ℝ ∞ (fun t => W t i))
    (h : ∀ t i, Sizes (rad (l t) i) (W t i) (D.join i) (D.stop i+shift (l t) i) (D.rim i))
    (i : J) : ContDiff ℝ ∞ (fun z : ℝ × P =>
      disk (D.solids (s z.1)) (l z.1) D.stop D.join (W z.1) i z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × P =>
      parameters (l z.1) D.stop D.join (W z.1) i z.2) :=
    Vary.section_smooth (rim:=D.rim) (L:=fun z : ℝ × P => l z.1)
      (W:=fun z => W z.1) (hl.comp contDiff_fst) ((hw i).comp contDiff_fst)
      contDiff_snd (fun z => h z.1 i)
  exact (D.smooth i).comp ((hs.comp contDiff_fst).prodMk hp)

end SphereQ.Tubes
end
