import Placement

/-! # Smooth moving inverse coordinates for an attachment disk -/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Placement TubesAt Width FootGerm)

variable {u : U} {F : Movie} {f : Map} {K : ℝ → Kit} {d R : Width} {t : ℝ} {p : P}

theorem foot_rank {a : P → S} (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hf : Imm f) (hr : Injective (fderiv ℝ (f ∘ a) p))
    {x : S} (hx : a p ∈ (chartAt P x).source) :
    Injective (fderiv ℝ (chartAt P x ∘ a) p) := by
  have hch : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt P x) (chartAt P x).source :=
    contMDiffOn_chart
  have hc := (chartAt P x).open_source.mem_nhds hx
  have hs := ((hch.contMDiffAt hc).comp p (ha p)).contDiffAt
  apply (Tubes.two_factors (h:=f ∘ param x) hs
    ((hf.1.comp (param_smooth x)).contDiff.contDiffAt) hr _).1
  filter_upwards [(ha.continuous.tendsto p).eventually_mem hc] with q hq
  exact (congrArg f ((chartAt P x).left_inv hq)).symm

theorem moving_germ {a : Tubes.Feet} {i : J}
    (ha : ContMDiff 𝓘(ℝ,ℝ × P) (𝓡 2) ∞ (uncurry (a i))) (hf : Imm f)
    (hr : Injective (fderiv ℝ (f ∘ a i t) p)) : FootGerm a i t p := by
  let x := a i t p
  let g := chartAt P x ∘ uncurry (a i)
  have hch : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt P x) (chartAt P x).source :=
    contMDiffOn_chart
  have hx : uncurry (a i) (t,p) ∈ (chartAt P x).source := mem_chart_source P x
  have hc := (chartAt P x).open_source.mem_nhds hx
  have hs : ContDiffAt ℝ ∞ g (t,p) := ((hch.contMDiffAt hc).comp _ (ha _)).contDiffAt
  have hv : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (a i t) :=
    ha.comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id).contMDiff
  have hi : Injective (fderiv ℝ (g ∘ Prod.mk t) p) := foot_rank hv hf hr hx
  have h0 := hs.hasStrictFDerivAt (by simp)
  have hd := (hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id p)
  rw [(h0.hasFDerivAt.comp p hd).fderiv] at hi
  let G := fun z => (z.1,g z)
  have hG : ContDiffAt ℝ ∞ G (t,p) := contDiffAt_fst.prodMk hs
  obtain ⟨B,hB,hI⟩ := Routing.immersed_differential h0 hi
  have hI' : Injective (fderiv ℝ G (t,p)) := hB.hasFDerivAt.fderiv.symm ▸ hI
  obtain ⟨L,hL⟩ := derivative_equiv hG hI' rfl
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hG.toOpenPartialHomeomorph G hL hn
  have he : (t,p) ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hL hn
  have he' : (t,ctr x) ∈ e.target := e.map_source he
  have h0' : e.symm (t,ctr x) = (t,p) := e.left_inv he
  have hS : ContDiffAt ℝ ∞ e.symm (t,ctr x) :=
    e.contDiffAt_symm he' (by rw [h0'];exact hL) (by rw [h0'];exact hG)
  have ht : Tendsto e.symm (𝓝 (t,ctr x)) (𝓝 (t,p)) := by
    simpa only [h0'] using hS.continuousAt.tendsto
  refine ⟨fun z => (e.symm z).2,hS.snd,congrArg Prod.snd h0',?_⟩
  filter_upwards [e.eventually_right_inverse he',
    ((ha.continuous.tendsto (t,p)).comp ht).eventually_mem hc] with z hz hw
  have hz' : ((e.symm z).1,chartAt P x (a i (e.symm z).1 (e.symm z).2)) = z := hz
  have h1 := congrArg Prod.fst hz'
  have h2 := congrArg Prod.snd hz'
  dsimp only at h1 h2
  change a i z.1 (e.symm z).2 = param x z.2
  rw [← h1,← h2]
  exact ((chartAt P x).left_inv hw).symm

theorem Sweep.germ (h : Sweep u F K d R) (hf : Regular F) (ht : t ∈ I) (i : J)
    (hp : ‖p‖ < R i) :
    FootGerm (fun i t => (K t).foot i) i t p := by
  have he := (h.common _ ht).2
  rw [← he] at hp
  exact moving_germ (h.foot i) (hf.2 t) ((h.valid t ht).regular_foot i p hp)

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.moving_germ
