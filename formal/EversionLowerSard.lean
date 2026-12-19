import EversionLowerBoundary

/-!
# Local parametric regular values

Only the germ near a full-rank zero is needed. Extend each such germ
by a smooth saturation of the input variables, and use a countable
subcover to retain a single null exceptional set of parameters.
-/

noncomputable section
open Set Function Filter MeasureTheory Module
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {X D Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Z] in
theorem smooth_extension {U : Set X} {x : X} {f : X → Z}
    (hs : ContDiffOn ℝ ∞ f U) (ho : U ∈ 𝓝 x) :
    ∃ g : X → Z, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 x] g := by
  have hv : (fun y => x + y) ⁻¹' U ∈ 𝓝 (0 : X) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by change U ∈ 𝓝 (x+0); rwa [add_zero])
  obtain ⟨_,h⟩ := ChartMovie.Crossing.saturation X
  obtain ⟨β,hβ,_,he,hmem,_⟩ := h _ hv
  let p := fun y => x + β (y-x)
  have hp : ContDiff ℝ ∞ p :=
    contDiff_const.add (hβ.comp (contDiff_id.sub contDiff_const))
  refine ⟨f ∘ p, hs.comp_contDiff hp (fun y => hmem (y-x)),?_⟩
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y := x))).tendsto x
  filter_upwards [ht.eventually he] with y hy
  simp [p,hy]

variable [MeasurableSpace D] [BorelSpace D]

theorem regular_ae {G : X × D → Z} {U : Set (X × D)} (ho : IsOpen U)
    (hs : ContDiffOn ℝ ∞ G U) (hd : finrank ℝ X ≤ finrank ℝ Z) :
    ∀ᵐ d ∂(Measure.addHaar : Measure D), ∀ x, (x,d) ∈ U → G (x,d) = 0 →
      Surjective (fderiv ℝ G (x,d)) → Surjective (fderiv ℝ (fun y => G (y,d)) x) := by
  have hext (z) (hz : z ∈ U) :
      ∃ g : X × D → Z, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 z, G =ᶠ[𝓝 y] g := by
    obtain ⟨g,hg,h⟩ := smooth_extension hs (ho.mem_nhds hz)
    exact ⟨g,hg,eventually_eventually_nhds.mpr h⟩
  choose g hg he using hext
  let V := fun z hz => {y | G =ᶠ[𝓝 y] g z hz}
  obtain ⟨s,hs',hv⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover' V he
  have : Countable s := hs'.to_subtype
  have hall : ∀ᵐ d ∂(Measure.addHaar : Measure D), ∀ i : s,
      d ∉ GP.exceptional (g i.val.val i.val.property) := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simpa using GP.exceptional_null (hg i.val.val i.val.property) hd
  filter_upwards [hall] with d hd'
  intro x hx hz hA
  obtain ⟨i,hi,heq⟩ := mem_iUnion₂.mp (hv hx)
  let F := g i.val i.property
  have hh : G =ᶠ[𝓝 (x,d)] F := heq
  have hr : Surjective (GP.partialD F (x,d)) := by
    by_contra h
    exact hd' ⟨i,hi⟩ ⟨(x,d),⟨hh.eq_of_nhds.symm.trans hz,by rwa [← hh.fderiv_eq],h⟩,rfl⟩
  have hx' : (fun y => G (y,d)) =ᶠ[𝓝 x] (fun y => F (y,d)) :=
    hh.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto x)
  rw [hx'.fderiv_eq,← GP.partialD_eq (hg i.val i.property)]
  exact hr

theorem exists_near {P Q : D → Prop}
    (h : ∀ᵐ d ∂(Measure.addHaar : Measure D), P d) (hk : ∀ᶠ d in 𝓝 0, Q d) :
    ∃ d, P d ∧ Q d := by
  obtain ⟨V,hV,ho,h₀⟩ := _root_.mem_nhds_iff.mp hk
  have hn : ¬ V ⊆ {d | ¬P d} := fun h' =>
    ho.measure_ne_zero _ ⟨0,h₀⟩ (measure_mono_null h' (ae_iff.mp h))
  obtain ⟨d,hd,hd'⟩ := not_subset.mp hn
  exact ⟨d,not_not.mp hd',hV hd⟩

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.regular_ae
