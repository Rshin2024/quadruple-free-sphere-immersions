import RouteCompatible

/-! # Preservation of the collars and their first jets -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

variable {F : Movie} {A : Curves} {m : Sites} {b t q : ℝ}

theorem SmoothData.perturb (h : SmoothData F A m) (hb : b < 1) (B : Param) :
    SmoothData (vary F B.1) (curve A m b B) m :=
  ⟨vary_smooth h.background _,(fun i => smooth_slice h b i B),h.feet,ends_match h hb B⟩

theorem SmoothData.curve_smooth (h : SmoothData F A m) (i : J) (t : ℝ) :
    ContDiff ℝ ∞ (A i t) :=
  (h.arcs i).comp (f:=fun q => (t,q)) (contDiff_const.prodMk contDiff_id)

theorem starts_deriv (h : SmoothData F A m) (hb : b < 1) (hq : q ≤ b)
    (B : Param) (i : J) (t : ℝ) :
    deriv (curve A m b B i t) q = deriv (A i t) q := by
  have hf := ((h.perturb hb B).curve_smooth i t).differentiable (by simp) q
  have hg := (h.curve_smooth i t).differentiable (by simp) q
  rw [← hf.derivWithin (uniqueDiffWithinAt_Iic q),← hg.derivWithin (uniqueDiffWithinAt_Iic q)]
  exact derivWithin_congr (fun _ hx => starts_fixed hb (le_trans hx hq) A m B i t)
    (starts_fixed hb hq A m B i t)

theorem ends_shift (hb : b < 1) (hq : 1 ≤ q) (A : Curves) (m : Sites)
    (B : Param) (i : J) (t : ℝ) :
    curve A m b B i t q = A i t q + cutoff t • B.1 (feature (m i t).val) := by
  have he : 1 ≤ (q-b)/(1-b) := (one_le_div (sub_pos.mpr hb)).mpr (by linarith)
  simp [curve,adjust,ramp,freeWeight,Real.smoothTransition.one_of_one_le he,
    cutoff_off (t:=(q-b)/(1-b)) (fun h => he.not_gt h.2)]

theorem ends_deriv (h : SmoothData F A m) (hb : b < 1) (B : Param) (i : J) (t : ℝ) :
    deriv (curve A m b B i t) 1 = deriv (A i t) 1 := by
  let c := cutoff t • B.1 (feature (m i t).val)
  have hf := ((h.perturb hb B).curve_smooth i t).differentiable (by simp) 1
  have hg := ((h.curve_smooth i t).differentiable (by simp) 1).add_const c
  rw [← deriv_add_const (f:=A i t) c,← hf.derivWithin (uniqueDiffWithinAt_Ici 1),
    ← hg.derivWithin (uniqueDiffWithinAt_Ici 1)]
  exact derivWithin_congr (fun _ hx => ends_shift hb hx A m B i t)
    (ends_shift hb le_rfl A m B i t)

def Clear (F : Movie) (A : Curves) (b : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i q, q ∈ Icc 0 b → ∀ x, F t x ≠ A i t q

theorem clear_near (h : SmoothData F A m) (hc : Clear F A b) :
    ∀ᶠ B : Param in 𝓝 0, Clear (vary F B.1) A b := by
  unfold Clear
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  apply eventually_all.mpr
  intro i
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro q hq
  apply uniform_eventual
  intro x
  have hf : Continuous (fun z : ((Param × ℝ) × ℝ) × S =>
      vary F z.1.1.1.1 z.1.1.2 z.2 - A i z.1.1.2 z.1.2) :=
    ((vary_continuous h.background).comp
      ((continuous_fst.fst.fst.fst.prodMk continuous_fst.fst.snd).prodMk continuous_snd)).sub
      ((h.arcs i).continuous.comp (continuous_fst.fst.snd.prodMk continuous_fst.snd))
  have hn : vary F (0:Param).1 t x - A i t q ≠ 0 := by
    change vary F 0 t x - A i t q ≠ 0
    rw [vary_zero]
    exact sub_ne_zero.mpr (hc _ ht i _ hq x)
  filter_upwards [(hf.tendsto (((0,t),q),x)).eventually (eventually_ne_nhds hn)] with z hz
  exact sub_ne_zero.mp hz

theorem clear_perturbed (hb : b < 1) {B : Param} (hc : Clear (vary F B.1) A b)
    (m : Sites) : Clear (vary F B.1) (curve A m b B) b := by
  intro t ht i q hq x
  rw [starts_fixed hb hq.2]
  exact hc t ht i q hq x

theorem time_compatible (ht : t ∉ Ioo (0:ℝ) 1) (B : Param)
    (h : Compatible F A t) : Compatible (vary F B.1) (curve A m b B) t := by
  have he : onArc (curve A m b B) t = onArc A t := by
    funext u
    unfold onArc val
    rw [times_fixed ht]
  unfold Compatible
  rw [he,vary_off F _ ht]
  exact h

theorem choose_near {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] {x : X} {p q : X → Prop}
    (hp : ∀ᶠ z in 𝓝 x, p z) (hq : ∀ᵐ z ∂μ, q z) : ∃ z, p z ∧ q z := by
  obtain ⟨W,hW,hO,hx⟩ := _root_.mem_nhds_iff.mp hp
  have hn : ¬W ⊆ {z | ¬q z} := fun h =>
    hO.measure_ne_zero μ ⟨_,hx⟩ (measure_mono_null h (ae_iff.mp hq))
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  exact ⟨z,hW hz,not_not.mp hz'⟩

end SphereQ.Route
end
#print axioms SphereQ.Route.ends_deriv
#print axioms SphereQ.Route.clear_near
