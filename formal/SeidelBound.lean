import AxisSweep
import Reduction
import SphereMinimum

/-! Seidel's Question 1.6 asks if three distinct components can exist.
The upper bound requires no sphere eversion obstruction. -/
namespace SphereQ.SeidelBound

theorem cancellation : SphereQ.Cancellation :=
  SphereQ.cancellation_of_normalized SphereQ.Attachments.normalized_transport

theorem no_three (x y z : Components) : x = y ∨ x = z ∨ y = z := by
  obtain ⟨f,rfl⟩ := surjective_component x
  obtain ⟨g,rfl⟩ := surjective_component y
  obtain ⟨h,rfl⟩ := surjective_component z
  by_cases he : cls f = cls g
  · exact .inl ((component_eq _ _).mpr (classes_eq.mp he))
  rcases cancellation.cover he (cls h) with hf|hg
  · exact .inr (.inl ((component_eq _ _).mpr (classes_eq.mp hf.symm)))
  · exact .inr (.inr ((component_eq _ _).mpr (classes_eq.mp hg.symm)))

theorem at_most_two : Nonempty (Components ↪ Bool) := by
  classical
  let p := component e
  refine ⟨⟨fun x => decide (x = p), ?_⟩⟩
  intro x y he
  have iff : x = p ↔ y = p := by simpa using he
  rcases no_three x y p with h|h|h
  · exact h
  · exact h.trans (iff.mp h).symm
  · exact (iff.mpr h).trans h.symm

/-- The actual regular homotopy formulation, without assuming separation. -/
theorem three_immersions (f g h : Map)
    (hf : Good Set.univ f) (hg : Good Set.univ g) (hh : Good Set.univ h) :
    Joined Set.univ f g ∨ Joined Set.univ f h ∨ Joined Set.univ g h := by
  rcases no_three (component ⟨f,hf⟩) (component ⟨g,hg⟩) (component ⟨h,hh⟩) with a|a|a
  · exact .inl ((component_eq _ _).mp a)
  · exact .inr (.inl ((component_eq _ _).mp a))
  · exact .inr (.inr ((component_eq _ _).mp a))

/-- Even count suffices without the lower bound. -/
theorem remove_even {F : Movie} (hr : Regular F) (ht : TransverseOn F 0 1)
    (h₀ : Free (F 0)) (h₁ : Free (F 1)) (hn : (times F 0 1).ncard % 2 = 0) :
    Joined Set.univ (F 0) (F 1) :=
  even_suffices cancellation hr zero_le_one ht h₀ h₁ hn

/-- The classical Max--Banchoff theorem is an explicit input here. -/
theorem full_of_eversion (hs : Separation) : Classification :=
  classification_of cancellation hs

end SphereQ.SeidelBound

#print axioms SphereQ.SeidelBound.cancellation
#print axioms SphereQ.SeidelBound.three_immersions
#print axioms SphereQ.SeidelBound.remove_even
#print axioms SphereQ.SeidelBound.no_three
#print axioms SphereQ.SeidelBound.at_most_two
#print axioms SphereQ.SeidelBound.full_of_eversion
