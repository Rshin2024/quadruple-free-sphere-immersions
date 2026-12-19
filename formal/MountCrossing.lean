import MountComparison

/-!
# Ordered insertion formulas on one connected source

The moving test equations and all four lifts use the same event chart.
Every eligible choice gives a regular bypass on the original sphere,
with the bubble sign fixed by that choice. A positive comparison time
corresponds to the departure slice.
-/

noncomputable section
namespace Mount.Window
open Filter Topology
open SphereQ (S U Map Joined)
open TestSpheres (Pt Scale firstFour priorFour priorFive crossingPt eventTime
  AuxiliaryChart velocity eligible)

variable {f : Map} {x : S} {u : U} (W : Window f x u) {r : ℝ} {k : Fin 4}

abbrev FourChart (r : ℝ) (s : Bool) (b : Signs) (k : Fin 4) :=
  AuxiliaryChart firstFour (b ∘ firstFour) id k (priorFour r s) 0

abbrev FiveChart (r : ℝ) (s : Bool) (i : Fin 5) (b : Signs) (k : Fin 4) :=
  AuxiliaryChart id (b ∘ id) i.succAbove k (priorFive r s i) (crossingPt r s i)

theorem four_ordered (hf : SphereQ.Good u f) (h : Scale r) (s : Bool) (b : Signs)
    (M : FourChart r s b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L := by
  exact W.replaced (b := b) M hf index_four Function.injective_id (TestSpheres.priorFour_smooth r s)
    (fun _ => h.four_ready _) origin_study
    (TestSpheres.priorFour_only r s (TestSpheres.reorder k)) (W.unique_four hf.free h s b)

theorem five_ordered (hf : SphereQ.Good u f) (h : Scale r) (s : Bool) (i : Fin 5) (b : Signs)
    (M : FiveChart r s i b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L := by
  exact W.replaced (b := b) M hf index_five Fin.succAbove_right_injective
    (TestSpheres.priorFive_smooth r s i) (fun _ => h.loop_ready _) (crossing_study h s i)
    (h.priorFive_only s i (TestSpheres.reorder k)) (W.unique_five hf.free h s i b)

theorem four_cross (hf : SphereQ.Good u f) (h : Scale r) (s : Bool) (b : Signs)
    (hk : eligible s k) :
    ∃ M : FourChart r s b k, ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L ∧
      ∀ η, ChartMovie.widthOK L η →
        Joined u (W.four r b (velocity s * SphereQ.window L)) (W.insertion (b := b) M L η) := by
  obtain ⟨M⟩ := h.four_chart s (b ∘ firstFour) hk
  refine ⟨M,?_⟩
  filter_upwards [W.four_ordered hf h s b M] with L hL
  refine ⟨hL,fun η hw => ?_⟩
  have hj := Replaced.joined W (b := b) M hL hw
  change Joined u (W.four r b (-velocity s * -SphereQ.window L)) _ at hj
  rwa [neg_mul_neg] at hj

theorem five_cross (hf : SphereQ.Good u f) (h : Scale r) (s : Bool) (i : Fin 5) (b : Signs)
    (hk : eligible s k) :
    ∃ M : FiveChart r s i b k, ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L ∧
      TestSpheres.ComparisonSlice r s i (eventTime r s i - SphereQ.window L) ∧
      ∀ η, ChartMovie.widthOK L η →
        Joined u (W.five r b (eventTime r s i + SphereQ.window L))
          (W.insertion (b := b) M L η) := by
  obtain ⟨M⟩ := h.five_chart s i b hk
  obtain ⟨δ,hδ,hd⟩ := h.comparison_ends s i
  have ht : Tendsto SphereQ.window (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous SphereQ.window := by unfold SphereQ.window; fun_prop
    simpa [SphereQ.window] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine ⟨M,?_⟩
  filter_upwards [W.five_ordered hf h s i b M,ht.eventually (eventually_lt_nhds hδ)] with L hL hl
  have hp : 0 < SphereQ.window L := by unfold SphereQ.window; have := hL.1; positivity
  refine ⟨hL,(hd _ hp hl.le).1,fun η hw => ?_⟩
  have hj := Replaced.joined W (b := b) M hL hw
  change Joined u (W.five r b (eventTime r s i - -SphereQ.window L)) _ at hj
  rwa [sub_neg_eq_add] at hj

end Mount.Window
