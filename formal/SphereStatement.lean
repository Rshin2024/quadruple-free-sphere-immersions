import SphereReverse

/-!
# Scope of the classification problem

This file identifies the target statement with the two-element path
component assertion, using Mathlib's ZerothHomotopy and the actual
compact-open smooth topology. The equivalence does not assume a
classification or give an inhabitant of either side.
-/
noncomputable section
open Set Function
namespace SphereQ

abbrev C := Classes univ
def component (f : Objects univ) : Components := ZerothHomotopy.mk (realized f)

theorem exists_representative {u : U} (x : Classes u) : ∃ f, cls f = x :=
  Quotient.exists_rep x

theorem component_eq (f g : Objects univ) :
    component f = component g ↔ Joined univ f.val g.val :=
  (componentEquiv univ isOpen_univ).injective.eq_iff.symm.trans classes_eq

theorem surjective_component : Surjective component := by
  intro x
  obtain ⟨f,rfl⟩ := ZerothHomotopy.mk_surjective x
  exact ⟨forgetSurface f,rfl⟩

/-- The proposed classification, as a proposition about the topological
space of maps and its distinguished parametrized embeddings. -/
def TwoPathComponents : Prop :=
  ∃ index : Components ≃ Bool, index (component e) = true ∧ index (component ne) = false

theorem target_iff : TwoClasses ↔ TwoPathComponents := by
  classical
  constructor
  · rintro ⟨hd,h⟩
    have sep : component e ≠ component ne := fun he => hd ((component_eq e ne).mp he)
    let l : Components → Bool := fun z => decide (z = component e)
    let r : Bool → Components := fun b => if b then component e else component ne
    have hl : LeftInverse r l := by
      intro z
      obtain ⟨f,rfl⟩ := surjective_component z
      have hx : component f = component e ∨ component f = component ne :=
        (h f.val f.property).imp (component_eq f e).mpr (component_eq f ne).mpr
      rcases hx with he|he
      · simp [l,r,he]
      · simp [l,r,he,sep.symm]
    have hr : RightInverse r l := by
      intro b
      cases b <;> simp [l,r,sep.symm]
    refine ⟨⟨l,r,hl,hr⟩,?_,?_⟩
    · change decide (component e = component e) = true
      simp
    · change decide (component ne = component e) = false
      simp [sep.symm]
  · rintro ⟨l,h0,h1⟩
    constructor
    · intro heq
      have he := congrArg l ((component_eq e ne).mpr heq)
      rw [h0,h1] at he
      contradiction
    · intro f hf
      let g : Objects univ := ⟨f,hf⟩
      cases he : l (component g) with
      | false => exact Or.inr ((component_eq g ne).mp (l.injective (he.trans h1.symm)))
      | true => exact Or.inl ((component_eq g e).mp (l.injective (he.trans h0.symm)))

theorem card_of_target (h : TwoClasses) : Nat.card Components = 2 := by
  obtain ⟨i,_,_⟩ := target_iff.mp h
  simp [Nat.card_congr i]

end SphereQ
end
#print axioms SphereQ.target_iff
#print axioms SphereQ.card_of_target
