import AccessMount
import AccessSwitch

/-!
# Generic backgrounds, regular access and the mounting chamber
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

variable {u : U} {f : Map} {a b : Y} {γ : Arc} {t : ℝ} {x : S}

theorem deriv_in_chart (hf : Imm f) {c : S} (hc : x ∈ (chartAt P c).source) (v : P) :
    ∃ w : P, derivAt f c (chartAt P c x) w = derivAt f x 0 v := by
  let k := chartAt P c
  let r := k ∘ param x
  have hk : ContMDiffOn (𝓡 2) (𝓡 2) ∞ k k.source := contMDiffOn_chart
  have hh : k.source ∈ 𝓝 (param x 0) := by rw [at_center]; exact k.open_source.mem_nhds hc
  have hr : ContDiffAt ℝ ∞ r 0 :=
    ((hk.contMDiffAt hh).comp 0 (param_smooth x 0)).contDiffAt
  have he : (f ∘ param c) ∘ r =ᶠ[𝓝 0] f ∘ param x := by
    filter_upwards [(param_smooth x).continuous.continuousAt.eventually_mem hh] with p hp
    exact congrArg f (k.left_inv hp)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((smooth_patch hf c).differentiable (by simp) _)
    (hr.differentiableAt (by simp)),show r 0 = k x by simp [r]] at he'
  exact ⟨fderiv ℝ r 0 v,DFunLike.congr_fun he' v⟩

theorem Passage.nontangent (h : Passage u f a b γ) (hf : Imm f)
    (hx : f x = γ t) (v : P) : derivAt f x 0 v ≠ deriv γ t := by
  obtain ⟨i,hi⟩ := GP.atlas x
  let c := GP.origin i
  let p := chartAt P c x
  obtain ⟨w,hw⟩ := deriv_in_chart hf hi v
  have he : f (param c p) = γ t := (congrArg f ((chartAt P c).left_inv hi)).trans hx
  have hd : Injective (fderiv ℝ (meeting f γ c) (t,p)) :=
    h.transverse i t (h.time ⟨x,hx⟩) p he
  have h₀ : HasDerivAt (fun s : ℝ => p+s • w) w 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p).congr_deriv (one_smul _ _)
  have ht : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id' _).const_add _
  have hm := ((meeting_smooth hf h.smooth c).differentiable (by simp) (t,p)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (ht.prodMk h₀) (by simp)
  have h₁ := ((smooth_patch hf c).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h₀ (by simp)
  have h₂ : HasDerivAt (fun s => γ (t+s)) (deriv γ t) 0 := by
    have hh := (h.smooth.differentiable (by simp) t).hasFDerivAt.comp_hasDerivAt_of_eq
      0 ht (by simp)
    exact hh.congr_deriv (h.smooth.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv.symm
  intro hn
  have hz : fderiv ℝ (meeting f γ c) (t,p) (1,w) = 0 :=
    (hm.unique (h₁.sub h₂)).trans (sub_eq_zero.mpr (hw.trans hn))
  have hzero := hd (hz.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hzero)

theorem generic_passage (hu : IsOpen u) (hc : uᶜ.Countable) (hf : Good u f)
    (ha : a ∈ u \ range f) (hb : b ∈ u \ range f) :
    ∃ (g : Map) (γ : Arc), Good u g ∧ Generic g ∧ Joined u f g ∧ Passage u g a b γ ∧
      (hits g γ).Finite ∧ (∀ t x, g x = γ t → ∀ v : P, derivAt g x 0 v ≠ deriv γ t) ∧
      ∀ δ > 0, Walk u g δ a b := by
  obtain ⟨g,hg,hr,hj,h₁,h₂⟩ := generic_avoiding hu hf ha.2 hb.2
  obtain ⟨γ,hγ⟩ := passage hg.imm hr.pairs hc ⟨ha.1,h₁⟩ ⟨hb.1,h₂⟩
  exact ⟨g,γ,hg,hr,hj,hγ,hγ.finite hg.imm,fun _ _ hx => hγ.nontangent hg.imm hx,
    fun _ => hγ.walk hg hu⟩

theorem chamber_wall (hu : IsOpen u) (hf : Good u f) (hr : Pairs f) (ha : a ∉ range f) :
    ∃ x, (∀ y, f y = f x → y = x) ∧ f x ∈ frontier (pathComponentIn (range f)ᶜ a) := by
  obtain ⟨x,C,e,R,hR,hx,_,h⟩ := mounting_windows hu hf hr ha
  have hcenter : C.toWorld 0 = f x := by
    obtain ⟨W,rfl,_,_,_⟩ := h (R/2) ⟨half_pos hR,half_lt_self hR⟩
    exact W.wall.center
  let g := fun L => C.toWorld (entry e L)
  have hg : Continuous g := C.smooth.continuous.comp (by unfold entry WallSwitch.origin; fun_prop)
  have hz : g 0 = f x := by
    simp [g,entry,WallSwitch.origin]
    exact hcenter
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (f x)) := by
    rw [← hz]
    exact (hg.tendsto _).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ L in 𝓝[>] (0 : ℝ), g L ∈ pathComponentIn (range f)ᶜ a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with L hL hl
    obtain ⟨_,_,_,_,harr⟩ := h L ⟨hL,hl⟩
    exact harr.joined.mono fun _ hm => hm.1
  refine ⟨x,hx,mem_closure_of_tendsto ht he,?_⟩
  exact fun hm => pathComponentIn_subset (interior_subset hm) (mem_range_self x)

end SphereQ.Access
end
#print axioms SphereQ.Access.generic_passage
#print axioms SphereQ.Access.chamber_wall
#print axioms SphereQ.Access.mounting_windows
