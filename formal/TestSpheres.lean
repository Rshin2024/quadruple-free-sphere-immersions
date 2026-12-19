import TestPasting

/-!
# Full auxiliary sphere tests

At all sufficiently small positive scales the four- and five-sphere
movies have the claimed events, with genuine regular parametrizations
and independent orientation choices. The sources at this stage are
disjoint copies of the two-sphere. The clearance results in TestClearance
refer to the region of the experiment and the removal intervals.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing

structure FourTest (r : ℝ) : Prop where
  stationary : (∀ t, t ≤ -r → fourPath r t = (-r,0)) ∧ (∀ t, r ≤ t → fourPath r t = (r,0))
  regular : ∀ i b, SphereQ.Allowed Set.univ (roundMovie (fourPath r) i b)
  coincidence : ∀ b t X, fourDistinct (assembledFour (fourPath r t) b) X ↔ X = 0 ∧ t = 0
  transverse : ∀ e : Equiv.Perm (Fin 4), ∀ o, (∀ k, o k ≠ 0) →
    Transverse (levels (fourPath r) 0 0 (labels 4 ∘ e) o)
  omissions : ∀ t, t ≠ 0 → ∀ k,
    let X := nearPoint (labels 4) k (fourPath r t)
    triple (retained (labels 4) k) (fourPath r t) X ∧
    (0 < residual (fourPath r t) X (labels 4 k) ↔
      if t < 0 then k = 0 ∨ k = 2 else k = 1 ∨ k = 3) ∧
    (0 < residual (fourPath r t) X (labels 4 k) → ∀ w, 0 < w →
      corridor (up X w) ∧ ∀ j, 0 < residual (fourPath r t) (up X w) (labels 4 j))

structure FiveTest (r : ℝ) : Prop where
  stationary : (∀ t, t ≤ 0 → loop r t = (-200*r,0)) ∧
    (∀ t, 805*r ≤ t → loop r t = (-200*r,0))
  regular : ∀ i b, SphereQ.Allowed Set.univ (roundMovie (loop r) i b)
  coincidence : ∀ b t X, fourDistinct (assembledFive (loop r t) b) X ↔
    ∃ i s, t = eventTime r s i ∧ X = crossingPt r s i
  count : ∀ b, {t | ∃ X, fourDistinct (assembledFive (loop r t) b) X}.ncard = 10
  fibres : ∀ b s i, {a | assembledFive (crossing r s i) b a = crossingPt r s i}.ncard = 4
  transverse : ∀ s i, ∀ e : Equiv.Perm (Fin 4), ∀ o, (∀ k, o k ≠ 0) →
    Transverse (levels (loop r) (eventTime r s i) (crossingPt r s i) (labels i ∘ e) o)
  signs : ∀ i, (0 < fifthResidual r true i ↔ i.val % 2 = 1) ∧
    (0 < fifthResidual r false i ↔ i.val % 2 = 0)
  comparison : ∀ s i, ∃ ε > 0, ∀ w, 0 < w → w ≤ ε →
      ComparisonSlice r s i (eventTime r s i - w) ∧
      ComparisonSlice r s i (eventTime r s i + w)

theorem Scale.four {r : ℝ} (h : Scale r) : FourTest r :=
  ⟨⟨fun _ => four_before h.pos,fun _ => four_after h.pos⟩,h.four_regular,h.four_event,
    fun e _ => h.four_transverse e,fun _ => h.four_omissions⟩

theorem Scale.five {r : ℝ} (h : Scale r) : FiveTest r :=
  ⟨⟨fun _ => loop_before h.pos,fun _ => loop_after h.pos⟩,h.oriented_loop,
    fun b t X => (oriented_five _ b X).trans (fiveMap_event h.pos h.small t X),
    h.oriented_events,h.oriented_fiber,fun s i e _ => h.five_transverse s i e,
    fifth_sign h.pos,h.comparison_ends⟩

theorem auxiliary_tests : ∀ᶠ r in 𝓝[>] (0 : ℝ), Scale r ∧ FourTest r ∧ FiveTest r :=
  scales.mono fun _ h => ⟨h,h.four,h.five⟩

theorem existence : ∃ r : ℝ, Scale r ∧ FourTest r ∧ FiveTest r := auxiliary_tests.exists

/-- Every eligible label can independently be placed last in an actual
covered comparison chart. Both tests use the same small scale. -/
theorem ordered_charts : ∀ᶠ r in 𝓝[>] (0 : ℝ), Scale r ∧
    (∀ s b k, eligible s k → Nonempty (AuxiliaryChart firstFour b id k (priorFour r s) 0)) ∧
    (∀ s i b k, eligible s k → Nonempty
      (AuxiliaryChart id b i.succAbove k (priorFive r s i) (crossingPt r s i))) :=
  scales.mono fun _ h => ⟨h,fun s b _ => h.four_chart s b,fun s i b _ => h.five_chart s i b⟩

/-- The comparison movie in each selected chart is smooth on every
component, avoids four distinct simultaneous preimages on the whole
source, and has the prescribed outgoing insertion. -/
theorem ordered_replacements : ∀ᶠ r in 𝓝[>] (0 : ℝ), Scale r ∧
    (∀ s b k, eligible s k →
      ∃ M : AuxiliaryChart firstFour b id k (priorFour r s) 0,
        ∀ᶠ L in 𝓝[>] (0 : ℝ), M.Replaced L) ∧
    (∀ s i b k, eligible s k →
      ∃ M : AuxiliaryChart id b i.succAbove k (priorFive r s i) (crossingPt r s i),
        ∀ᶠ L in 𝓝[>] (0 : ℝ), M.Replaced L) :=
  scales.mono fun _ h => ⟨h,fun s b _ => h.four_replacement s b,
    fun s i b _ => h.five_replacement s i b⟩

end TestSpheres
end
#print axioms TestSpheres.ordered_replacements
#print axioms TestSpheres.ordered_charts
#print axioms TestSpheres.AuxiliaryChart.substitution
#print axioms TestSpheres.existence
#print axioms TestSpheres.stopping_sphere
#print axioms TestSpheres.larger_exit
#print axioms TestSpheres.Ready.pair
#print axioms TestSpheres.TripleChart.points
#print axioms TestSpheres.TripleChart.far_off
#print axioms TestSpheres.far_midpoint
