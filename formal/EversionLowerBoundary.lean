import EversionLowerBalance

/-!
# The signed boundary theorem for compact regular curves

A zero of f subject to the inequalities gᵢ ≥ 0 contributes at an active
face the sign of the derivative of (f,gᵢ). At every regular boundary
point exactly one inequality is active. Its determinant determines the
jump of the indicator of the compact region along a positive parameter.
-/

noncomputable section
open Set Function Filter
open ChartMovie.Crossing (derivative_equiv)
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def face (U : Set E) (f : E → Z) (g : ι → E → ℝ) (i : ι) :=
  cut U f g ∩ g i ⁻¹' {(0 : ℝ)}

open Classical in
def contribution (e : (Z × ℝ) ≃L[ℝ] E) (U : Set E) (f : E → Z)
    (g : ι → E → ℝ) (i : ι) (x : E) : ℤ :=
  if x ∈ face U f g i then sign (weight e f (g i) x) else 0

theorem charge_eq (e : (Z × ℝ) ≃L[ℝ] E) (U : Set E) (f : E → Z)
    (g : ι → E → ℝ) (i : ι) : charge e U f g i = ∑ᶠ x, contribution e U f g i x := by
  classical
  simp only [charge,contribution,face,mem_inter_iff,mem_preimage,mem_singleton_iff]

variable {U : Set E} {f : E → Z} {g : ι → E → ℝ} {e : (Z × ℝ) ≃L[ℝ] E}

theorem contribution_support (e : (Z × ℝ) ≃L[ℝ] E) (U : Set E) (f : E → Z)
    (g : ι → E → ℝ) (i : ι) :
    support (contribution e U f g i) = face U f g i := by
  classical
  ext x
  by_cases h : x ∈ face U f g i
  · by_cases hp : 0 < weight e f (g i) x <;> simp [mem_support,contribution,h,sign,hp]
  · simp [mem_support,contribution,h]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem face_finite (e : (Z × ℝ) ≃L[ℝ] E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hc : IsCompact (cut U f g)) (i : ι)
    (hb : ∀ x ∈ cut U f g, g i x = 0 →
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x))) :
    (face U f g i).Finite := by
  let := FiniteDimensional.complete ℝ E
  have hcont := (hg i).continuousOn.mono (show cut U f g ⊆ U from fun _ h => h.1)
  have hk : IsCompact (face U f g i) := hc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  apply hk.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let F := fun y => (f y,g i y)
  have h₀ := hf.contDiffAt (ho.mem_nhds hx.1.1)
  have h₁ := (hg i).contDiffAt (ho.mem_nhds hx.1.1)
  have hs : ContDiffAt ℝ ∞ F x := h₀.prodMk h₁
  have hi : Injective (fderiv ℝ F x) := by
    have he := (h₀.differentiableAt (by simp)).hasFDerivAt.prodMk
      (h₁.differentiableAt (by simp)).hasFDerivAt
    unfold F
    rw [he.fderiv]
    exact hb x hx.1 hx.2
  obtain ⟨A,ha⟩ := derivative_equiv hs hi (equal_dim e)
  let H := hs.toOpenPartialHomeomorph F ha (by simp)
  have hm : x ∈ H.source := hs.mem_toOpenPartialHomeomorph_source ha (by simp)
  refine ⟨H.source,H.open_source,Set.ext fun y => ?_⟩
  have he (z) (hz : z ∈ face U f g i) : H z = 0 := Prod.ext hz.1.2.1 hz.2
  constructor
  · rintro ⟨hy,hz⟩
    exact H.injOn hy hm ((he y hz).trans (he x hx).symm)
  · rintro rfl
    exact ⟨hm,hx⟩

variable [Fintype ι]

private def indicatorCut (U : Set E) (f : E → Z) (g : ι → E → ℝ) :=
  (cut U f g).indicator (fun _ => (1 : ℤ))

omit [FiniteDimensional ℝ Z] in
private theorem point_data (e : (Z × ℝ) ≃L[ℝ] E) (ho : IsOpen U)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) (hc : IsCompact (cut U f g))
    (hone : ∀ i j, ∀ x ∈ cut U f g, g i x = 0 → g j x = 0 → i = j)
    (hb : ∀ i, ∀ x ∈ cut U f g, g i x = 0 →
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x)))
    (x : E) :
    ∃ l r : ℤ, (x ∉ cut U f g → l = 0 ∧ r = 0) ∧
      (r-l = ∑ i, contribution e U f g i x) ∧
      ∀ (p : ℝ → E) (t : ℝ), Curve e f p t → p t = x →
        (∀ᶠ s in 𝓝[<] t, indicatorCut U f g (p s) = l) ∧
        (∀ᶠ s in 𝓝[>] t, indicatorCut U f g (p s) = r) := by
  classical
  let K := cut U f g
  let u := indicatorCut U f g
  have hzero {z} (hz : z ∉ K) : u z = 0 := indicator_of_notMem hz _
  have hone' {z} (hz : z ∈ K) : u z = 1 := indicator_of_mem hz _
  by_cases hx : x ∈ K
  swap
  · refine ⟨0,0,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
    · simp [contribution,face,show x ∉ cut U f g from hx]
    · intro p t hp he
      have hn : ∀ᶠ s in 𝓝 t, u (p s) = 0 :=
        (hp.continuousAt.eventually_mem (hc.isClosed.isOpen_compl.mem_nhds
          (show p t ∈ Kᶜ by rwa [he]))).mono fun _ hs => hzero hs
      exact ⟨hn.filter_mono nhdsWithin_le_nhds,hn.filter_mono nhdsWithin_le_nhds⟩
  have hU : U ∈ 𝓝 x := ho.mem_nhds hx.1
  have hstrict (i) (hi : g i x ≠ 0) : ∀ᶠ y in 𝓝 x, 0 < g i y :=
    ((hg i).contDiffAt hU).continuousAt.tendsto.eventually
      (lt_mem_nhds (lt_of_le_of_ne (hx.2.2 i) hi.symm))
  by_cases ht : ∃ i, g i x = 0
  swap
  · push Not at ht
    have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < g i y :=
      eventually_all.mpr fun i => hstrict i (ht i)
    refine ⟨1,1,fun hn => (hn hx).elim,?_,?_⟩
    · simp [contribution,face,ht]
    · intro p t hp he
      have ht' : Tendsto p (𝓝 t) (𝓝 x) := he ▸ hp.continuousAt.tendsto
      have hh : ∀ᶠ s in 𝓝 t, u (p s) = 1 := by
        filter_upwards [hp.level,ht'.eventually hpos,ht'.eventually
          (eventually_mem_set.mpr hU)] with s hs hs' hu
        exact hone' ⟨hu,hs,fun i => (hs' i).le⟩
      exact ⟨hh.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds⟩


  obtain ⟨i,hi⟩ := ht
  have other (j) (hj : j ≠ i) : g j x ≠ 0 := fun hz => hj (hone j i x hx hz hi)
  have hsum : ∑ j, contribution e U f g j x = sign (weight e f (g i) x) := by
    rw [Finset.sum_eq_single i]
    · exact if_pos (show x ∈ face U f g i from ⟨hx,hi⟩)
    · intro j _ hj
      exact if_neg (show x ∉ face U f g j from fun h => other _ hj h.2)
    · simp
  have hv : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → 0 < g j y := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    exact (hstrict j (other j hj)).mono fun _ h _ => h
  have htest (p : ℝ → E) (t : ℝ) (hp : Curve e f p t) (he : p t = x) :
      ∀ᶠ s in 𝓝 t, (0 < g i (p s) → u (p s) = 1) ∧ (g i (p s) < 0 → u (p s) = 0) := by
    have ht' : Tendsto p (𝓝 t) (𝓝 x) := he ▸ hp.continuousAt.tendsto
    filter_upwards [hp.level,ht'.eventually hv,ht'.eventually
      (eventually_mem_set.mpr hU)] with s hs hs' hu
    constructor
    · intro hh
      apply hone'
      refine ⟨hu,hs,fun j => ?_⟩
      by_cases hj : j = i
      · rw [hj]; exact hh.le
      exact (hs' j hj).le
    exact fun hh => hzero (fun h => hh.not_ge (h.2.2 i))
  have hn : weight e f (g i) x ≠ 0 := (gauge_ne e).mpr (hb i x hx hi)
  have hd : DifferentiableAt ℝ (g i) x :=
    ((hg i).contDiffAt hU).differentiableAt (by simp)
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · refine ⟨1,0,fun hm => (hm hx).elim,by simp [hsum,sign,hneg.not_gt],?_⟩
    intro p t hp he
    have hh := htest p t hp he
    have hm := hp.decreases (g := g i) (by rwa [he]) (by rwa [he])
    rw [he,hi] at hm
    exact ⟨(hm.1.and (hh.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h.2.1 h.1,
      (hm.2.and (hh.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h.2.2 h.1⟩
  · refine ⟨0,1,fun hm => (hm hx).elim,by simp [hsum,sign,hpos],?_⟩
    intro p t hp he
    have hh := htest p t hp he
    have hm := hp.increases (g := g i) (by rwa [he]) (by rwa [he])
    rw [he,hi] at hm
    exact ⟨(hm.1.and (hh.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h.2.2 h.1,
      (hm.2.and (hh.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h.2.1 h.1⟩

theorem regular_boundary (e : (Z × ℝ) ≃L[ℝ] E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hc : IsCompact (cut U f g))
    (hone : ∀ i j, ∀ x ∈ cut U f g, g i x = 0 → g j x = 0 → i = j)
    (hb : ∀ i, ∀ x ∈ cut U f g, g i x = 0 →
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x)))
    (hs : ∀ x ∈ cut U f g, Surjective (fderiv ℝ f x)) :
    ∑ i, charge e U f g i = 0 := by
  choose l r hout he hp using point_data e ho hg hc hone hb
  have hh : ∀ i, HasFiniteSupport (contribution e U f g i) := by
    intro i
    unfold HasFiniteSupport
    rw [contribution_support]
    exact face_finite e ho hf hg hc i (hb i)
  have heq : r-l = fun x => ∑ i, contribution e U f g i x := funext he
  have hfin : HasFiniteSupport (r-l) := heq.symm ▸ HasFiniteSupport.sum hh Finset.univ
  have hu : Signal e f (indicatorCut U f g) l r := fun p t ht => hp _ p t ht rfl
  have hcs (x) (hx : x ∈ cut U f g) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
    (ho.eventually_mem hx.1).mono fun _ hy => hf.contDiffAt (ho.mem_nhds hy)
  have hsum := signal_balance hc (fun _ hx => hx.2.1) hcs hs hu hfin
    (fun x hx => ⟨indicator_of_notMem hx _,hout x hx⟩)
  simp_rw [he] at hsum
  rw [finsum_sum_comm _ _ (fun i _ => hh i)] at hsum
  simpa only [charge_eq] using hsum

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.regular_boundary
