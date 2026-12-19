import SphereMaps
import Seams

/-!
# From sheet labels to smooth regular homotopies of the two-sphere

A chart satisfying the coverage and separation hypotheses of Seams
need only have locally constant discrete labels on the affected region.
Smoothness and differential rank of its two coordinate functions both
follow from the old immersion and the affine plane equations.
-/

noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Pasting
open scoped Topology ContDiff Manifold
namespace SphereQ

abbrev Codes := ℝ → S → Option Planes

def LocalLabels (F : Movie) (c : Codes) (L : ℝ) : Prop :=
  ∀ t x, normSq (F t x) ≤ (21*L)^2 →
   ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ p : P, c z.1 z.2 = some (code i p)

variable {a : Fin 3 → ℝ} {F : Movie} {c : Codes} {L η t : ℝ} {u : U}

theorem plane_form (a : Fin 3 → ℝ) (L : ℝ) (i : Option (Fin 3)) :
    ∃ (A : P →L[ℝ] Y) (v : ℝ → Y), Injective A ∧ ContDiff ℝ ∞ v ∧
      ∀ t p, baseline a L t (code i p) = v t + A p := by
  cases i with
  | some k =>
    let A := (MarkedDisks.frame k).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
    refine ⟨A,fun _ => 0,?_,contDiff_const,?_⟩
    · intro x y he
      exact congrArg Prod.fst (frame_injective k he)
    · intro t p
      change original k p = 0 + place k (-0) (p 0) (p 1)
      rw [zero_add,neg_zero]
      rfl
  | none =>
    let A := coordinates.comp (MarkedFrame.straight a 0).toContinuousLinearMap
    let v : ℝ → Y := fun t => coordinates (rimQ L t • MarkedFrame.ν a 0)
    refine ⟨A,v,coords_inj.comp (MarkedFrame.straight a 0).injective,?_,?_⟩
    · have hr : ContDiff ℝ ∞ (bypassTime) :=
        Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
      have hq : ContDiff ℝ ∞ (rimQ L) :=
        contDiff_const.mul ((contDiff_const.mul hr).sub contDiff_const)
      exact coordinates.contDiff.comp (hq.smul contDiff_const)
    · intro t p
      exact map_add coordinates _ _

theorem smooth_code (h : Chart F c a L) (hf : Regular F) (hc : LocalLabels F c L)
    (t : ℝ) (x : S) (hs : normSq (F t x) ≤ (21*L)^2) :
    SmoothCodeAt c (chartAt P x).symm (t, chartAt P x x) := by
  let k := chartAt P x
  let φ := k.symm
  let z := (t,k x)
  obtain ⟨i,hi⟩ := hc t x hs
  obtain ⟨A,v,ha,hv,he⟩ := plane_form a L i
  obtain ⟨B',hB'⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let B := B'.toContinuousLinearMap
  have hB (q : P) : B (A q) = q := DFunLike.congr_fun hB' q
  let m : ℝ → P → P := fun s y => B (F s (φ y) - v s)
  have ho : k.symm (k x) = x := k.left_inv (mem_chart_source _ _)
  have hcont : Tendsto (fun w : ℝ × P => (w.1,φ w.2)) (𝓝 z) (𝓝 (t,x)) := by
    have hφ : ContinuousAt φ z.2 := k.continuousAt_symm (k.map_source (mem_chart_source _ _))
    have hh : ContinuousAt (fun w : ℝ × P => (w.1,φ w.2)) z :=
      continuousAt_fst.prodMk (hφ.comp (f:=Prod.snd) continuousAt_snd)
    have hk := hh.tendsto
    simp only [z,φ,ho] at hk
    exact hk
  have hdata : ∀ᶠ w : ℝ × P in 𝓝 z,
      c w.1 (φ w.2) = some (code i (m w.1 w.2)) ∧
      F w.1 (φ w.2) = v w.1 + A (m w.1 w.2) := by
    filter_upwards [hcont.eventually hi] with w hw
    obtain ⟨p,hp⟩ := hw
    have hm : F w.1 (φ w.2) = v w.1 + A p :=
      ((h.iso _).original _ _ hp).trans (he _ _)
    have hd : m w.1 w.2 = p := by
      unfold m
      rw [hm,add_sub_cancel_left,hB]
    rw [hd]
    exact ⟨hp,hm⟩
  have hsm : ContDiffAt ℝ ∞ (uncurry m) z :=
    B.contDiff.contDiffAt.comp z (f := fun w => F w.1 (φ w.2) - v w.1)
      ((hf.chart t x).1.sub (hv.contDiffAt.comp z contDiffAt_fst))
  refine ⟨i,m,hsm,?_,hdata.mono fun _ q => q.1⟩
  have htime : Tendsto (fun p => (t,p)) (𝓝 (k x)) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have eq : F t ∘ φ =ᶠ[𝓝 (k x)] (fun p => v t + A (m t p)) :=
    (htime.eventually hdata).mono fun _ q => q.2
  have hi' : Injective (fderiv ℝ (F t ∘ φ) (k x)) := (hf.chart t x).2
  have hd : ContDiffAt ℝ ∞ (m t) (k x) :=
    hsm.comp _ (f := fun p => (t,p)) (contDiffAt_const.prodMk contDiffAt_id)
  have hm := hd.differentiableAt (by simp)
  have hv' := (A.hasFDerivAt.comp (k x) hm.hasFDerivAt).const_add (v t)
  rw [eq.fderiv_eq] at hi'
  change Injective (fderiv ℝ (fun p => v t + (⇑A ∘ m t) p) (k x)) at hi'
  rw [hv'.fderiv] at hi'
  intro p q heq
  exact hi' (congrArg A heq)

def replace (F : Movie) (c : Codes) (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) :
    Movie := substitute F c (complete hL he a)

theorem replacement_regular (h : Chart F c a L) (hf : Regular F) (hc : LocalLabels F c L)
    (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    Regular (replace F c hL he a) := by
  apply regular_of_charts
  intro t x
  exact regular_at (φ:=(chartAt P x).symm) h (local_comparison hL he ha) (hf.chart t x)
    (fun hs => smooth_code h hf hc t x (by rwa [(chartAt P x).left_inv
      (mem_chart_source _ _)] at hs))

theorem replacement_allowed (h : Chart F c a L) (hf : Regular F) (hc : LocalLabels F c L)
    (hu : ∀ t x, F t x ∈ u) (hb : ∀ y : Y, normSq y ≤ (21*L)^2 → y ∈ u)
    (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    Allowed u (replace F c hL he a) := by
  have hr := replacement_regular h hf hc hL he ha
  refine ⟨hr.1,fun t => ⟨hr.2 t,?_,?_⟩⟩
  · rintro y p ⟨hi,hp⟩
    exact actual (h.iso t) hL he ha y p hi hp
  · intro x
    by_cases hq : replace F c hL he a t x = F t x
    · rw [hq]; exact hu _ _
    · obtain ⟨y,hy,eq⟩ := (changed (h.iso t) (local_comparison hL he ha) x hq).2
      have heq : y = replace F c hL he a t x := eq
      rw [← heq]
      exact hb y hy

def insertAt (F : Movie) (c : Codes) (L η : ℝ) (a : Fin 3 → ℝ) : Map :=
  paste (F 2) id (c 2) (target a L η)

/-- This comparison is between parametrized sphere maps with the same
source. The new family covers all four planes inside the event chart.
The neighborhood of a puncture outside the modification is unchanged. -/
theorem crossing_sphere (h : Chart F c a L) (hf : Regular F) (hc : LocalLabels F c L)
    (hu : ∀ t x, F t x ∈ u) (hb : ∀ y : Y, normSq y ≤ (21*L)^2 → y ∈ u)
    (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    Joined u (F (-2)) (insertAt F c L η a) ∧
    Good u (insertAt F c L η a) ∧
    {X | normSq X ≤ (60*L)^2 ∧ MarkedRound.ThreeAt (insertAt F c L η a) X} = twelvePoints a L ∧
    (twelvePoints a L).ncard = 12 := by
  have hA := replacement_allowed h hf hc hu hb hL he ha
  have h0 : replace F c hL he a (-2) = F (-2) :=
    pre_event h (local_comparison hL he ha) le_rfl
  have h1 : replace F c hL he a 2 = insertAt F c L η a := by
    unfold replace substitute insertAt
    rw [end_map ha hL he le_rfl]
  rw [← h0,← h1]
  exact ⟨Joined.of_times hA _ _,hA.good _,chart_twelve h hL he ha le_rfl⟩

end SphereQ
end
#print axioms SphereQ.smooth_code
#print axioms SphereQ.replacement_regular
#print axioms SphereQ.crossing_sphere
