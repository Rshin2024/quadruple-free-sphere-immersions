import Seams
import Routing
import BadCoding
import Additional
import Taper

/-!
# Entry point for the marked-triple calculation

The four components of Planes are three retained parameter planes and
one more plane. Every conclusion below uses the same explicit family.
The additional imported modules address source coordinates, tapering,
coorientations and the hypotheses of the exterior transport argument.
See C12 for the scope and README.md for the map of files.
-/
noncomputable section
open ChartMovie MarkedDisks MarkedRound Set

theorem marked_comparison {a : Fin 3 → ℝ} {L η : ℝ}
    (hL : 0 < L) (he : η ∈ Ioc (0:ℝ) (L/1000000))
    (ha : ∀ i, a i = -1 ∨ a i = 1) :
    let F := complete hL he a
    LocalComparison a L η F ∧
    (∀ t (p : Fin 4 → Planes), Function.Injective p → ∀ X, ¬ ∀ i, F t (p i) = X) ∧
    (∀ t ≤ -2, {X | ThreeAt (F t) X}.ncard = 4) ∧
    (∀ t ≥ 2, {X | ThreeAt (F t) X} = twelvePoints a L ∧
      (twelvePoints a L).ncard = 12) ∧
    (∀ t ≥ 2, {X | normSq (X - pole L) < (L/3)^2 ∧ ThreeAt (F t) X}.ncard = 8) ∧
    (∀ t ≥ 2, ∀ (i : Fin 4) X,
      (normSq (X - pole L) = (L/3)^2 ∧ hits label (F t) X i) ↔
      Sleeves.circle a L η (Sleeves.cutDistance L η) i X) := by
  exact ⟨local_comparison hL he ha, no_four ha hL he,fun _ ht => initial_four ha hL he ht,
    fun _ ht => explicit_twelve ha hL he ht,fun _ ht => eight_open ha hL he ht,
    fun _ ht => Sleeves.port_iff ha hL he ht⟩

end
#print axioms marked_comparison
