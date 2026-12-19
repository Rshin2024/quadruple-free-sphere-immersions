import FootPathMotion

/-!
# One positive radius for all times and all four feet

The differential of (t,p) ↦ (t,Hᵢ(t,p)) is invertible at every centre.
Its local inverse controls nearby points on the same disk. Distinct
centres give an open separation condition for different labels.
Compactness is applied only after both statements are joint in time.
-/

noncomputable section
namespace SphereQ.Attachments.FeetPath
open Set Filter Function Topology Metric
open Tubes (J)
open scoped ContDiff

variable {H : Planar}

theorem spatial_derivative {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ → P → Z} (h : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) (p : P) :
    fderiv ℝ (F t) p = (fderiv ℝ (uncurry F) (t,p)).comp (ContinuousLinearMap.inr ℝ ℝ P) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p)
  exact ((h.differentiable (by simp) (t,p)).hasFDerivAt.comp p hd).fderiv

theorem Motion.derivative (h : Motion H) (i : J) :
    Continuous (fun z : P × ℝ => fderiv ℝ (H i z.2) z.1) := by
  simp_rw [spatial_derivative (h.smooth i)]
  exact (((h.smooth i).continuous_fderiv (by simp)).comp
    (continuous_snd.prodMk continuous_fst)).clm_comp continuous_const

theorem Motion.eventual_rank (h : Motion H) :
    ∀ᶠ p in 𝓝 (0:P), ∀ i t, t ∈ I → Injective (fderiv ℝ (H i t) p) := by
  refine eventually_all.mpr fun i => ?_
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  exact ((h.derivative i).continuousAt (x := ((0:P),t))).eventually_mem
    (ContinuousLinearMap.isOpen_injective.mem_nhds (h.rank i t))

theorem Motion.near (h : Motion H) (i : J) (t : ℝ) :
    ∃ V ∈ 𝓝 (t,(0:P)), InjOn (fun z : ℝ × P => (z.1,H i z.1 z.2)) V := by
  have h0 := (h.smooth i).contDiffAt (x := (t,0))
  have hs := h0.hasStrictFDerivAt (by simp)
  have hi : Injective (fun v => fderiv ℝ (uncurry (H i)) (t,0) (0,v)) := by
    have ht := h.rank i t
    rw [spatial_derivative (h.smooth i)] at ht
    exact ht
  obtain ⟨B,hB,hI⟩ := Routing.immersed_differential hs hi
  let G := fun z : ℝ × P => (z.1,H i z.1 z.2)
  have hg : ContDiffAt ℝ ∞ G (t,0) := contDiffAt_fst.prodMk h0
  have he : Injective (fderiv ℝ G (t,0)) := hB.hasFDerivAt.fderiv.symm ▸ hI
  obtain ⟨A,hA⟩ := ChartMovie.Crossing.derivative_equiv hg he rfl
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hg.toOpenPartialHomeomorph G hA hn
  exact ⟨e.source,e.open_source.mem_nhds (hg.mem_toOpenPartialHomeomorph_source hA hn),e.injOn⟩

theorem Motion.local_pair (h : Motion H) (i j : J) (t : ℝ) :
    ∀ᶠ z in 𝓝 ((0:P × P),t), H i z.2 z.1.1 = H j z.2 z.1.2 →
      i = j ∧ z.1.1 = z.1.2 := by
  have hc : Continuous (fun z : (P × P) × ℝ => (z.2,z.1.1)) :=
    continuous_snd.prodMk continuous_fst.fst
  have hd : Continuous (fun z : (P × P) × ℝ => (z.2,z.1.2)) :=
    continuous_snd.prodMk continuous_fst.snd
  by_cases he : i = j
  · subst j
    obtain ⟨V,hv,hi⟩ := h.near i t
    filter_upwards [(hc.tendsto (0,t)).eventually_mem hv,(hd.tendsto (0,t)).eventually_mem hv]
      with z ha hb he
    have hh := hi ha hb (Prod.ext rfl he)
    exact ⟨rfl,congrArg Prod.snd hh⟩
  have hne := isOpen_ne_fun ((h.smooth i).continuous.comp hc) ((h.smooth j).continuous.comp hd)
  filter_upwards [hne.eventually_mem
    (show ((0:P × P),t) ∈ _ from (h.centers t).ne he)] with z hz heq
  exact (hz heq).elim

theorem Motion.eventual_injective (h : Motion H) :
    ∀ᶠ p in 𝓝 (0:P × P), ∀ i j t, t ∈ I → H i t p.1 = H j t p.2 → i = j ∧ p.1 = p.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => h.local_pair i j t

theorem Motion.uniform (h : Motion H) :
    ∃ r > (0:ℝ), (∀ t ∈ I, ∀ i p, ‖p‖ ≤ r → Injective (fderiv ℝ (H i t) p)) ∧
      (∀ t ∈ I, ∀ i p j q, ‖p‖ ≤ r → ‖q‖ ≤ r → H i t p = H j t q → i = j ∧ p = q) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h.eventual_rank
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h.eventual_injective
  let r := min ε δ / 2
  have hl : r < min ε δ := half_lt_self (by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  refine ⟨r,by unfold r; positivity,fun t ht i p hp =>
    he (y := p) (by rw [dist_zero_right]; exact hp.trans_lt h1) i t ht,?_⟩
  intro t ht i p j q hp hq
  exact hd (y := (p,q)) (by
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt (hp.trans_lt h2) (hq.trans_lt h2)) i j t ht

end SphereQ.Attachments.FeetPath
