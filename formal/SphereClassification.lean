import Loop
import Pulse
import Parity
import SphereUpper

/-!
# Classification of smooth sphere immersions without quadruple points

The proof combines the geometric cancellation theorem with a separate
parity obstruction. In the lower bound, the based loop computation,
the invariance under a regular square, and the one-crossing eversion
are all used as proved Lean results.
-/
noncomputable section
open Set Function
namespace SphereQ

/-- The mod-two count vanishes on every transverse based loop. -/
theorem loop_even {F : Movie} (hf : Regular F) (ht : TransverseOn F 0 1)
    (h0 : F 0 = outward) (h1 : F 1 = outward) :
    (times F 0 1).ncard % 2 = 0 :=
  Loops.based_even Loops.pulse_induction Loops.square_parity hf ht h0 h1

theorem one_crossing_eversion : 1 ∈ counts outward inward :=
  Morin.eversion cancellation

/-- No quadruple-free regular homotopy turns the standard sphere
inside out. No genericity assumption is made on a hypothetical path. -/
theorem separation : ¬Joined univ outward inward :=
  Loops.separation cancellation Loops.pulse_induction Loops.square_parity

/-- Every eversion has four distinct points with a common image. -/
theorem every_eversion {F : Movie} (hf : Regular F)
    (h0 : F 0 = outward) (h1 : F 1 = inward) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ y : Y, ∃ p : Fin 4 → S, Injective p ∧ ∀ i, F t (p i) = y := by
  by_contra hn
  apply separation
  rw [← h0,← h1]
  apply hf.free_interval (fun _ _ => mem_univ _) zero_le_one
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h0];exact e.property.free
  rcases ht.2.eq_or_lt with he'|he'
  · rw [he',h1];exact ne.property.free
  exact fun y p h => hn ⟨t,⟨he,he'⟩,y,p,h⟩

theorem two_classes : TwoClasses := cancellation.classes separation

/-- Exactly two topological path components, with prescribed values
on the outward and inward embeddings. -/
theorem exactly_two :
    ∃ index : Components ≃ Bool,
      index (component e) = true ∧ index (component ne) = false :=
  target_iff.mp two_classes

theorem component_count : Finite Components ∧ Nat.card Components = 2 :=
  ⟨no_more_than_two.1,card_of_target two_classes⟩

theorem distinct_components : component e ≠ component ne :=
  fun h => separation ((component_eq e ne).mp h)

/-- Both implications of the parity criterion, on an arbitrary closed
interval. The end slices need only be quadruple-free. -/
theorem parity {F : Movie} {a b : ℝ} (hf : Regular F) (hab : a ≤ b)
    (ht : TransverseOn F a b) (ha : Free (F a)) (hb : Free (F b)) :
    Joined univ (F a) (F b) ↔ (times F a b).ncard % 2 = 0 :=
  parity_criterion cancellation separation hf hab ht ha hb

theorem classification : Classification :=
  classification_iff_separation.mpr separation

end SphereQ
end
#print axioms SphereQ.loop_even
#print axioms SphereQ.one_crossing_eversion
#print axioms SphereQ.separation
#print axioms SphereQ.every_eversion
#print axioms SphereQ.two_classes
#print axioms SphereQ.exactly_two
#print axioms SphereQ.component_count
#print axioms SphereQ.distinct_components
#print axioms SphereQ.parity
#print axioms SphereQ.classification
