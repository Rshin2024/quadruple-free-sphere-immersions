import OrientationRank

/-! # Orientation on the whole of a stereographic chart -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open TestSpheres (det orientation)
open Mount (e₁ e₂)
open WallSwitch (patch)
open Tubes (Section J)

variable {a : P → S} {p : P} {f g : Map} {u : U} {K : Kit}

theorem chart_comp {x : S} (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hx : a p ∈ (chartAt P x).source) :
    ContDiffAt ℝ ∞ (chartAt P x ∘ a) p ∧
    a =ᶠ[𝓝 p] param x ∘ (chartAt P x ∘ a) := by
  have hch : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt P x) (chartAt P x).source :=
    contMDiffOn_chart
  have hc := (chartAt P x).open_source.mem_nhds hx
  refine ⟨((hch.contMDiffAt hc).comp p (ha p)).contDiffAt,?_⟩
  filter_upwards [(ha.continuous.tendsto p).eventually_mem hc] with q hq
  exact ((chartAt P x).left_inv hq).symm

theorem rank_comp_at {X : P → P} {g : P → Y}
    (hX : ContDiffAt ℝ ∞ X p) (hg : ContDiffAt ℝ ∞ g (X p))
    (hi : Injective (fderiv ℝ X p)) (hj : Injective (fderiv ℝ g (X p))) :
    Injective (fderiv ℝ (g ∘ X) p) := by
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hX.differentiableAt (by simp))]
  exact hj.comp hi

theorem chart_center_rank (hf : Imm f) (x : S) :
    Injective (fderiv ℝ (f ∘ param x) (ctr x)) :=
  (inj_iff _ _ (hf.1 x)).mp (hf.2 x)

theorem intrinsic_rank (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (hf : Imm f)
    (h : Injective (fderiv ℝ (chartAt P (a p) ∘ a) p)) :
    Injective (fderiv ℝ (f ∘ a) p) := by
  obtain ⟨hs,he⟩ := chart_comp (p:=p) ha (mem_chart_source P (a p))
  have hc : f ∘ a =ᶠ[𝓝 p] (f ∘ param (a p)) ∘ (chartAt P (a p) ∘ a) :=
    he.fun_comp f
  rw [hc.fderiv_eq]
  exact rank_comp_at hs ((hf.1.comp (param_smooth _)).contDiff.contDiffAt) h
    (chart_center_rank hf _)

theorem transfer_rank (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hf : Imm f) (hg : Imm g) (hi : Injective (fderiv ℝ (f ∘ a) p)) :
    Injective (fderiv ℝ (g ∘ a) p) :=
  intrinsic_rank ha hg (foot_rank ha hf hi (mem_chart_source _ _))

theorem coord_param (x : S) (p : P) : chartAt P x (param x p) = p :=
  (chartAt P x).right_inv (by rw [param_target];exact mem_univ _)

theorem param_mem (x : S) (p : P) : param x p ∈ (chartAt P x).source :=
  (chartAt P x).map_target (by rw [param_target];exact mem_univ _)

theorem param_rank (hf : Imm f) (x : S) (p : P) :
    Injective (fderiv ℝ (f ∘ param x) p) := by
  apply intrinsic_rank (param_smooth x) hf
  let y := param x p
  let A := chartAt P y ∘ param x
  let B := chartAt P x ∘ param y
  obtain ⟨hA,he⟩ := chart_comp (p:=p) (param_smooth x) (mem_chart_source P y)
  have hB : ContDiffAt ℝ ∞ B (A p) := by
    apply (chart_comp (param_smooth y) _).1
    change param y (ctr y) ∈ (chartAt P x).source
    rw [param_center]
    exact param_mem x p
  have hh : B ∘ A =ᶠ[𝓝 p] id := by
    filter_upwards [he] with q hq
    exact (congrArg (chartAt P x) hq.symm).trans (coord_param x q)
  have hi := hh.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p (hB.differentiableAt (by simp)) (hA.differentiableAt (by simp)),
    fderiv_id] at hi
  intro v w hv
  have he' : (fderiv ℝ B (A p)).comp (fderiv ℝ A p) v =
      (fderiv ℝ B (A p)).comp (fderiv ℝ A p) w := congrArg (fderiv ℝ B (A p)) hv
  rw [hi] at he'
  exact he'

theorem patch_eq_param (x : S) : patch x = param x := by
  funext p; rw [patch,center_zero,add_zero]

theorem continuous_det {Z : Type*} [TopologicalSpace Z] {a b c : Z → Y}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun z => det (a z) (b z) (c z)) := by
  unfold det
  fun_prop

theorem polar_cont (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) :
    Continuous (polar a) := by
  have h := (outward_regular.1.comp ha).contDiff
  have hg := h.continuous
  have hd := h.continuous_fderiv (by simp)
  exact continuous_det hg (hd.clm_apply continuous_const) (hd.clm_apply continuous_const)

theorem polar_patch (x : S) (p : P) :
    0 < orientation (twist x) * polar (patch x) p := by
  have hc : Continuous (polar (patch x)) := by
    rw [patch_eq_param]; exact polar_cont (param_smooth x)
  have hn (q : P) : polar (patch x) q ≠ 0 := by
    rw [patch_eq_param]; exact polar_ne (param_smooth x) (param_rank outward_regular _ _)
  by_cases h : polar (patch x) 0 < 0
  · simp [twist,h,orientation]
    by_contra! h'
    obtain ⟨q,hq⟩ := intermediate_value_univ 0 p hc ⟨h.le,h'⟩
    exact hn q hq
  simp [twist,h,orientation]
  by_contra! h'
  obtain ⟨q,hq⟩ := intermediate_value_univ p 0 hc ⟨h',le_of_not_gt h⟩
  exact hn q hq

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.param_rank
#print axioms SphereQ.Attachments.polar_patch
