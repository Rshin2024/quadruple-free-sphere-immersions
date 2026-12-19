import ParitySpace

/-! # Ordinary smooth maps on the ambient incidence space -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

variable {H : Sheet} {h : Height} {z : E} {F G : Movie}

theorem points_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun z : E => z.2.2.1 i) :=
  (contDiff_apply ℝ V i).comp contDiff_snd.snd.fst

theorem open_region : IsOpen region := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn : ∀ᶠ w in 𝓝 z, ∀ i, w.2.2.1 i ≠ 0 :=
    eventually_all.mpr fun i => ((points_smooth i).continuous.tendsto z).eventually
      (eventually_ne_nhds (hz.1 i))
  have hp : ∀ᶠ w in 𝓝 z, ∀ i j, i ≠ j → w.2.2.1 i ≠ w.2.2.1 j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    filter_upwards [(((points_smooth i).continuous.continuousAt (x:=z)).ne_iff_eventually_ne
      (points_smooth j).continuous.continuousAt).mp (hz.2.ne he)] with _ ha
    exact fun _ => ha
  filter_upwards [hn,hp] with w hw hq
  exact ⟨hw,fun i j he => Classical.byContradiction fun h => hq i j h he⟩

theorem radial_at {v : V} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ,V) (𝓡 2) ∞ radial v := by
  let c := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun y : V => c • y) :=
    (c • ContinuousLinearMap.id ℝ V).contMDiff
  have hr := radial_smooth (radial v)
  rw [radial_val hv] at hr
  apply (hr.comp v (f:=fun y => c • y) (hs v)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hv] with y hy
  have h : y = ‖y‖ • unit (radial y) := by
    rw [radial_val hy,smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  change radial y = radial (c • y)
  calc
    _ = radial ((c * ‖y‖) • unit (radial y)) :=
      (radial_pos _ (mul_pos hc (norm_pos_iff.mpr hy))).symm
    _ = _ := by rw [mul_smul,← h]

theorem params_smooth : ContMDiff 𝓘(ℝ,E) Square ∞ (fun z : E => (z.1,z.2.1)) :=
  contDiff_fst.contMDiff.prodMk contDiff_snd.fst.contMDiff

theorem smooth_residual (hd : Deformation F G H) :
    ContDiffOn ℝ ∞ (residual H) region := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  have hr := (radial_at (hz.1 i)).comp z (f:=fun w : E => w.2.2.1 i)
    ((points_smooth i).contMDiff z)
  have hh : ContDiffAt ℝ ∞ (fun w : E => H (w.1,w.2.1) (radial (w.2.2.1 i))) z :=
    ((hd.smooth _).comp z ((params_smooth _).prodMk hr)).contDiffAt
  exact (((points_smooth i).norm_sq ℝ).contDiffAt.sub contDiffAt_const).prodMk
    (hh.sub contDiffAt_snd.snd.snd)

theorem smooth_values (hg : Generic H h) (i : Fin 4) :
    ContDiff ℝ ∞ (fun z => values h z i) :=
  hg.smooth.comp (f:=fun z : E => ((z.1,z.2.1),z.2.2.1 i))
    ((contDiff_fst.prodMk contDiff_snd.fst).prodMk (points_smooth i))

theorem smooth_tests (hg : Generic H h) (i : Wall) : ContDiff ℝ ∞ (tests h i) := by
  rcases i with b|b|k
  · cases b
    · exact contDiff_fst
    exact contDiff_const.sub contDiff_fst
  · cases b
    · exact contDiff_snd.fst
    exact contDiff_const.sub contDiff_snd.fst
  exact (smooth_values hg _).sub (smooth_values hg _)

theorem sheet_patch (hd : Deformation F G H) (x : S) :
    ContDiff ℝ ∞ (fun z : Params × P => H z.1 (param x z.2)) := by
  have h1 : ContMDiff 𝓘(ℝ,Params × P) Square ∞ (@Prod.fst Params P) :=
    (contDiff_fst.comp contDiff_fst).contMDiff.prodMk
      (contDiff_snd.comp contDiff_fst).contMDiff
  have h2 : ContMDiff 𝓘(ℝ,Params × P) 𝓘(ℝ,P) ∞ (@Prod.snd Params P) := contDiff_snd.contMDiff
  exact (hd.smooth.comp (h1.prodMk ((param_smooth x).comp h2))).contDiff

def surfaces (hd : Deformation F G H) (p : Params) : Surface := ⟨H p,(hd.rank p).1⟩

theorem sheet_first (hd : Deformation F G H) : FirstOrder (surfaces hd) := by
  refine ⟨hd.smooth.continuous,fun x => ?_⟩
  let g := fun z : Params × P => H z.1 (param x z.2)
  let j := ContinuousLinearMap.inr ℝ Params P
  have hs : ContDiff ℝ ∞ g := sheet_patch hd x
  have he (z : Params × P) : fderiv ℝ ((surfaces hd z.1).rep x) z.2 =
      (fderiv ℝ g z).comp j := by
    have hp : HasFDerivAt (fun v => (z.1,v)) j z.2 :=
      (hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (((hs.differentiable (by simp) z).hasFDerivAt).comp z.2 hp).fderiv
  simp_rw [he]
  exact (hs.continuous_fderiv (by simp)).clm_comp continuous_const

end SphereQ.Parity
end
#print axioms SphereQ.Parity.smooth_residual
#print axioms SphereQ.Parity.sheet_first
