import CrossingPlacement

/-!
# Reduction of the global claims to a local comparison and eversion

An edge here is the two-way insertion comparison extracted from a
genuine event. The reduction uses the actual path components and the
number of event times. Neither remaining hypothesis is asserted as a
theorem in this file.
-/
noncomputable section
open Set Function
namespace SphereQ

/-- Two actual insertion comparisons out of the same class have the
same opposite class. The hypothesis is only about realizable edges. -/
def Cancellation : Prop :=
  ∀ ⦃x y z : C⦄, Reciprocal univ x y → Reciprocal univ x z → y = z

/-- The independent eversion obstruction, in the precise same category
of smooth homotopies as the conclusion. -/
def Separation : Prop := ¬ Joined univ outward inward

variable {x y z : C} {n : ℕ} {F : Movie} {a b : ℝ}

theorem Reciprocal.reverse (h : Reciprocal univ x y) : Reciprocal univ y x := ⟨h.2,h.1⟩

theorem Chain.reduce (hc : Cancellation) (h : Chain (Reciprocal univ) n x z) :
    (n%2 = 0 ∧ x = z) ∨ (n%2 = 1 ∧ Reciprocal univ x z) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @step m u v w _ e ih =>
    rcases ih with ⟨he,rfl⟩ | ⟨ho,hb⟩
    · exact .inr ⟨by omega,e⟩
    exact .inl ⟨by omega,hc hb.reverse e⟩

theorem Cancellation.distance (hc : Cancellation) (x z : C) :
    x = z ∨ Reciprocal univ x z := by
  obtain ⟨_,h⟩ := placement_connected x z
  exact (h.reduce hc).imp And.right And.right

theorem Cancellation.cover (hc : Cancellation) (hne : x ≠ y) (z : C) : z = x ∨ z = y := by
  have hb := (hc.distance x y).resolve_left hne
  rcases hc.distance x z with h|h
  · exact .inl h.symm
  exact .inr (hc h hb)

theorem Separation.different (hs : Separation) : cls e ≠ cls ne :=
  fun h => hs (classes_eq.mp h)

theorem Cancellation.no_loop (hc : Cancellation) (hs : Separation)
    (he : Reciprocal univ x x) : False := by
  have h (z : C) : x = z := (hc.distance x z).elim id (hc he)
  exact hs.different ((h _).symm.trans (h _))

theorem Chain.even_of_equal (hc : Cancellation) (hs : Separation)
    (h : Chain (Reciprocal univ) n x z) (he : x = z) : n%2 = 0 := by
  subst z
  rcases h.reduce hc with h|h
  · exact h.1
  exact (hc.no_loop hs h.2).elim

theorem Cancellation.classes (hc : Cancellation) (hs : Separation) : TwoClasses := by
  refine ⟨hs,fun f hf => ?_⟩
  exact (hc.cover hs.different (cls ⟨f,hf⟩)).imp classes_eq.mp classes_eq.mp

theorem Cancellation.components (hc : Cancellation) (hs : Separation) : TwoPathComponents :=
  target_iff.mp (hc.classes hs)

theorem at_iff {u : U} {x y : Classes u} {f g : Map} (hf : At u f x) (hg : At u g y) :
    Joined u f g ↔ x = y := by
  obtain ⟨hf,rfl⟩ := hf
  obtain ⟨hg,rfl⟩ := hg
  exact (classes_eq (f:=⟨f,hf⟩) (g:=⟨g,hg⟩)).symm

theorem even_suffices (hc : Cancellation) (h : Regular F) (hab : a ≤ b)
    (ht : TransverseOn F a b) (ha : Free (F a)) (hb : Free (F b))
    (hn : (times F a b).ncard % 2 = 0) : Joined univ (F a) (F b) := by
  obtain ⟨x,hx⟩ := At.exists (u:=univ) (f:=F a) ⟨h.2 _,ha,fun _ => mem_univ _⟩
  obtain ⟨z,hz⟩ := At.exists (u:=univ) (f:=F b) ⟨h.2 _,hb,fun _ => mem_univ _⟩
  have hc' := placement_chain h isOpen_univ (fun _ _ => mem_univ _) hab ht hx hz
  apply (at_iff hx hz).mpr
  rcases hc'.reduce hc with h|h
  · exact h.2
  exact (zero_ne_one (hn.symm.trans h.1)).elim

theorem parity_criterion (hc : Cancellation) (hs : Separation) (h : Regular F) (hab : a ≤ b)
    (ht : TransverseOn F a b) (ha : Free (F a)) (hb : Free (F b)) :
    Joined univ (F a) (F b) ↔ (times F a b).ncard % 2 = 0 := by
  refine ⟨fun hj => ?_,even_suffices hc h hab ht ha hb⟩
  obtain ⟨x,hx⟩ := At.exists (u:=univ) (f:=F a) ⟨h.2 _,ha,fun _ => mem_univ _⟩
  have he := placement_chain h isOpen_univ (fun _ _ => mem_univ _) hab ht hx (hx.transport hj)
  exact he.even_of_equal hc hs rfl

theorem component_parity (hc : Cancellation) (hs : Separation)
    (h : Regular F) (hab : a ≤ b) (ht : TransverseOn F a b)
    (ha : Good univ (F a)) (hb : Good univ (F b)) :
    component ⟨F a,ha⟩ = component ⟨F b,hb⟩ ↔ (times F a b).ncard % 2 = 0 :=
  (component_eq _ _).trans (parity_criterion hc hs h hab ht ha.free hb.free)

end SphereQ
end
#print axioms SphereQ.Cancellation.components
#print axioms SphereQ.even_suffices
#print axioms SphereQ.parity_criterion
#print axioms SphereQ.component_parity
