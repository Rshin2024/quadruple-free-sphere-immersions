import FullGPFamily
import FullGPCompact

/-!
# Persistence of the fourfold events

Choose one ordering of each old fibre and one source chart for each
of its four entries. The implicit function theorem gives a unique
nearby solution in these charts. Any other ordering of the same old
fibre can be relabelled into the chosen charts.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S} {A : World →L[ℝ] Levels}

def InWindow (F : Movie) (p : Fin 4 → S) (U : Set (Data 4)) (d : Coefficients)
    (r : Data 4) := r ∈ U ∧ system (variation F d) p r = 0

theorem nearby_distinct (p : Fin 4 → S) (hp : Injective p) (t : ℝ) (y : Y) :
    ∀ᶠ r : Data 4 in 𝓝 (t,0,y), Injective (points p r) := by
  suffices ∀ᶠ r : Data 4 in 𝓝 (t,0,y), ∀ i j, i ≠ j → points p r i ≠ points p r j from
    this.mono fun _ h i j he => Classical.byContradiction fun hn => h i j hn he
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hi => (hi h).elim
  have hc (i) : Continuous (fun r : Data 4 => points p r i) :=
    (param_smooth (p i)).continuous.comp ((continuous_apply i).comp continuous_snd.fst)
  have hq : points p (t,0,y) i ≠ points p (t,0,y) j := by
    simp only [points,Pi.zero_apply,at_center]
    exact hp.ne h
  exact ((((hc i).continuousAt (x:=(t,0,y))).ne_iff_eventually_ne
    (hc j).continuousAt).mp hq).mono fun _ hx _ => hx

theorem window (hf : Regular F) (ho : Ordinary F t y p A) (ht : t ∈ OpenI)
    {W : Set ℝ} (hw : W ∈ 𝓝 t) :
    ∃ U : Set (Data 4), IsOpen U ∧ (t,0,y) ∈ U ∧
      ∀ᶠ d : Coefficients in 𝓝 0,
        (∀ r ∈ U, r.1 ∈ W ∧ r.1 ∈ OpenI ∧ Injective (points p r)) ∧
        ∃! r, InWindow F p U d r := by
  let r : Data 4 := (t,0,y)
  have hz : parametric F p (r,0) = 0 := by
    funext i
    rw [parametric,Trace.variation_zero]
    change F t (param (p i) 0) - y = 0
    rw [at_center,ho.value,sub_self]
  have hi : Injective (fderiv ℝ (fun x => parametric F p (x,0)) r) := by
    simp only [parametric,Trace.variation_zero]
    exact centered_rank hf ho ⟨ho.distinct,ho.value⟩
  have ht' : ∀ᶠ x : Data 4 in 𝓝 r, x.1 ∈ W ∧ x.1 ∈ OpenI :=
    (continuous_fst.tendsto r).eventually
      ((eventually_mem_set.mpr hw).and (isOpen_Ioo.eventually_mem ht))
  have hp := ht'.and (nearby_distinct p ho.distinct t y)
  have he : ∀ᶠ z : Data 4 × Coefficients in 𝓝 (r,0),
      z.1.1 ∈ W ∧ z.1.1 ∈ OpenI ∧ Injective (points p z.1) :=
    ((continuous_fst.tendsto _).eventually hp).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩
  exact Boundary.simple_persists four_dim (parametric_smooth hf.1 p).contDiffAt hz hi he

def reindex (F : Movie) (p : Fin 4 → S) (σ : Fin 4 → Fin 4)
    (w : Coefficients × Tuple) : Data 4 :=
  (w.2.1,coords p (w.2.2 ∘ σ),variation F w.1 w.2.1 (w.2.2 0))

theorem reform (hf : Regular F) (ho : Ordinary F t y p A)
    {q : Fin 4 → S} {v : Y} (hq : Coincidence (F t) q v)
    {U : Set (Data 4)} (hu : U ∈ 𝓝 (t,0,y)) :
    ∀ᶠ w : Coefficients × Tuple in 𝓝 (0,(t,q)),
      ∀ z, Coincidence (variation F w.1 w.2.1) w.2.2 z →
        ∃ r, InWindow F p U w.1 r ∧ r.1 = w.2.1 ∧ r.2.2 = z := by
  obtain ⟨rfl,he⟩ := Parity.same_preimages ho hq
  choose σ hσ using fun i => (show p i ∈ range q by rw [he];exact mem_range_self _)
  let a : Coefficients × Tuple := (0,(t,q))
  have hx (i) : q (σ i) ∈ (chartAt P (p i)).source := by rw [hσ]; exact mem_chart_source _ _
  have hc (i) : Continuous (fun w : Coefficients × Tuple => w.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd
  have hm : ∀ᶠ w in 𝓝 a, ∀ i, w.2.2 (σ i) ∈ (chartAt P (p i)).source :=
    eventually_all.mpr fun i => ((hc (σ i)).tendsto a).eventually
      ((chartAt P (p i)).open_source.eventually_mem (hx i))
  have hq' : ContinuousAt (fun w : Coefficients × Tuple => coords p (w.2.2 ∘ σ)) a :=
    continuousAt_pi.mpr fun i =>
      ((chartAt P (p i)).continuousAt (hx i)).comp
        (f:=fun w : Coefficients × Tuple => w.2.2 (σ i)) (hc _).continuousAt
  have hv : Continuous (fun w : Coefficients × Tuple => variation F w.1 w.2.1 (w.2.2 0)) :=
    (Trace.first hf.1).value.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk (hc 0))
  have hs : ContinuousAt (reindex F p σ) a :=
    continuousAt_snd.fst.prodMk (hq'.prodMk hv.continuousAt)
  have heq : reindex F p σ a = (t,0,v) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      change chartAt P (p i) (q (σ i)) = 0
      rw [hσ]
      exact center_zero _
    change variation F 0 t (q 0) = v
    rw [Trace.variation_zero,hq.2]
  rw [← heq] at hu
  filter_upwards [hm,hs.preimage_mem_nhds hu] with w hw hw' z hz
  refine ⟨reindex F p σ w,⟨hw',?_⟩,rfl,hz.2 0⟩
  funext i
  change variation F w.1 w.2.1 ((chartAt P (p i)).symm
    (chartAt P (p i) (w.2.2 (σ i)))) - variation F w.1 w.2.1 (w.2.2 0) = 0
  rw [(chartAt P (p i)).left_inv (hw i),hz.2,hz.2,sub_self]

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.window
#print axioms SphereQ.FullGP.reform
