import AxisSweep
import Reduction
import SphereMinimum

/-!
# The upper bound for quadruple-free immersions of the two-sphere

The theorem no_more_than_two is unconditional. Its conclusion uses
Mathlib's path components. Finiteness is included explicitly, so the
zero convention for Nat.card of an infinite type cannot weaken it.

The obstruction to a quadruple-free eversion is a separate lower bound.
The last theorem isolates precisely its role in the full classification.
-/
noncomputable section
open Set Function
namespace SphereQ

theorem pointed_uniqueness : PointedUnique :=
  Reduction.pointed Attachments.normalized_transport

theorem insertion_unique {x y z : C} (hy : Applied univ x y) (hz : Applied univ x z) :
    y = z := pointed_uniqueness.applied hy hz

theorem cancellation : Cancellation := pointed_uniqueness.cancellation

theorem class_pair : ∃ y : C, ∀ z : C, z = cls e ∨ z = y := by
  by_cases h : ∀ z : C, z = cls e
  · exact ⟨cls e,fun z => .inl (h z)⟩
  push Not at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,cancellation.cover hy.symm⟩

theorem component_surjection : ∃ p : Bool → Components, Surjective p ∧ p true = component e := by
  obtain ⟨y,h⟩ := class_pair
  let b := componentEquiv univ isOpen_univ
  let p : Bool → Components := fun k => if k then component e else b.symm y
  refine ⟨p,fun z => ?_,rfl⟩
  rcases h (b z) with hz|hz
  · exact ⟨true,b.injective hz.symm⟩
  exact ⟨false,b.injective ((b.apply_symm_apply y).trans hz.symm)⟩

/-- The space of smooth immersions with at most three preimages of
each point has at most two path components. -/
theorem no_more_than_two : Finite Components ∧ Nat.card Components ≤ 2 := by
  obtain ⟨p,hp,_⟩ := component_surjection
  refine ⟨Finite.of_surjective p hp,?_⟩
  simpa using Nat.card_le_card_of_surjective p hp

/-- The even direction does not require an eversion theorem. -/
theorem even_join {F : Movie} {a b : ℝ} (h : Regular F) (hab : a ≤ b)
    (ht : TransverseOn F a b) (ha : Free (F a)) (hb : Free (F b))
    (hn : (times F a b).ncard % 2 = 0) : Joined univ (F a) (F b) :=
  even_suffices cancellation h hab ht ha hb hn

/-- When the endpoints are in different components, one ordinary
quadruple event suffices and is necessary. -/
theorem sharp_count {f g : Map} (hf : Good univ f) (hg : Good univ g)
    (hn : ¬Joined univ f g) : IsLeast (counts f g) 1 :=
  minimum_one cancellation hf hg hn

theorem classification_iff_separation : Classification ↔ Separation :=
  ⟨fun h => (target_iff.mpr h.1).1,classification_of cancellation⟩

end SphereQ
end
#print axioms SphereQ.pointed_uniqueness
#print axioms SphereQ.insertion_unique
#print axioms SphereQ.cancellation
#print axioms SphereQ.component_surjection
#print axioms SphereQ.no_more_than_two
#print axioms SphereQ.even_join
#print axioms SphereQ.sharp_count
#print axioms SphereQ.classification_iff_separation
