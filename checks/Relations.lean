import Std

/-!
# Conditional algebra in Sections 8 and 9

This file uses only the Lean standard library. No geometry is postulated
as an axiom. The hypotheses of the theorems below are the inputs from the
geometric arguments. In particular, the existence of a crossing history
or a five-sphere loop is never inferred from the local chart calculation.
-/

namespace InsertionRelations

variable {X : Type} {F G D : X → X}

/-- Perform one of two operations at each step, with no restriction on
the order. The two counters record the numbers of steps of each kind. -/
inductive Walk (F G : X → X) : Nat → Nat → X → X → Prop where
  | nil (x) : Walk F G 0 0 x x
  | left {i j x y} : Walk F G i j x y → Walk F G (i+1) j x (F y)
  | right {i j x y} : Walk F G i j x y → Walk F G i (j+1) x (G y)

def power (F : X → X) : Nat → X → X
  | 0, x => x
  | i+1, x => F (power F i x)

def Invol (F : X → X) := ∀ x, F (F x) = x

/-- The two eligible negative-side omissions give a common output. On
return, either of the two bubble signs is allowed. For the extreme sign
counts both symbols stand for the single available operation. -/
def FourTest (F G : X → X) :=
  ∀ x, ∃ y, F x = y ∧ G x = y ∧ (F y = x ∨ G y = x)

theorem four (test : FourTest F G) : F = G ∧ Invol F := by
  have same : F = G := by
    funext x
    obtain ⟨y,hf,hg,_⟩ := test x
    exact hf.trans hg.symm
  subst G
  refine ⟨rfl,?_⟩
  intro x
  obtain ⟨y,hf,_,hr⟩ := test x
  rw [hf]
  exact hr.elim id id

theorem commute_power (hc : ∀ x, G (F x) = F (G x)) (i : Nat) (x : X) :
    G (power F i x) = power F i (G x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [power,hc,ih,power]

theorem normalize (hc : ∀ x, G (F x) = F (G x)) {i j : Nat} {x y : X}
    (h : Walk F G i j x y) : y = power F i (power G j x) := by
  induction h with
  | nil => rfl
  | left _ ih => rw [ih,power]
  | right _ ih => rw [ih,commute_power hc];rfl

theorem fifth (hf : Invol F) (x : X) : power F 5 x = F x := by
  simp [power, show ∀ y, F (F y) = y from hf]

theorem ten (hf : Invol F) (hg : Invol G)
    (hc : ∀ x, G (F x) = F (G x))
    (loop : ∀ x, Walk F G 5 5 x x) : F = G := by
  funext x
  have h := normalize hc (loop x)
  rw [fifth hf,fifth hg] at h
  exact (congrArg F h).trans (hf _)

/-- Five indices and the two sign choices at each. At indices 0 and
4 set both choices to the sole available operation. No equation about
a single test input is promoted to a global relation. -/
theorem pointed (A B : Nat → X → X)
    (test : ∀ i, i ≤ 4 → FourTest (A i) (B i))
    (hc : ∀ i, i < 4 → ∀ x, A i (A (i+1) x) = A (i+1) (A i x))
    (loop : ∀ i, i < 4 → ∀ x, Walk (A (i+1)) (A i) 5 5 x x) :
    Invol (A 0) ∧ ∀ i, i ≤ 4 → A i = A 0 ∧ B i = A 0 := by
  have inv (i : Nat) (hi : i ≤ 4) := (four (test i hi)).2
  have collapse (i : Nat) (hi : i ≤ 4) : A i = A 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < 4 := by omega
      exact (ten (inv (i+1) hi) (inv i (by omega)) (hc i lt) (loop i lt)).trans
        (ih (by omega))
  exact ⟨inv 0 (by decide), fun i hi =>
    ⟨collapse i hi, (four (test i hi)).1.symm.trans (collapse i hi)⟩⟩


/-- The input of the last step is the sequence of classes at successive
events. A zero-event segment is constant on the set of Q-free classes. -/
inductive Events (D : X → X) : Nat → X → X → Prop where
  | nil (x) : Events D 0 x x
  | next {k x y} : Events D k x y → Events D (k+1) x (D y)

theorem parity_formula (hD : Invol D) {x y : X} {k : Nat} (h : Events D k x y) :
    y = if k % 2 = 0 then x else D x := by
  induction h with
  | nil => rfl
  | @next k x y _ ih =>
    by_cases hk : k % 2 = 0
    · rw [ih,if_pos hk,if_neg (by omega)]
    · rw [ih,if_neg hk,if_pos (by omega),hD]

theorem two_classes {e n : X} (hne : e ≠ n) (hD : Invol D)
    (reach : ∀ y, ∃ k, Events D k e y) :
    D e = n ∧ D n = e ∧ (∀ x, x = e ∨ x = n) ∧
      (∀ x y k, Events D k x y → (x = y ↔ k % 2 = 0)) := by
  have exhaust (y) : y = e ∨ y = D e := by
    obtain ⟨k,h⟩ := reach y
    rw [parity_formula hD h]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have de : D e = n := ((exhaust n).resolve_left hne.symm).symm
  have dn : D n = e := by rw [← de, hD]
  have two (x : X) : x = e ∨ x = n := de ▸ exhaust x
  refine ⟨de,dn,two,?_⟩
  intro x y k h
  have moves : x ≠ D x := by
    rcases two x with hx | hx
    · rw [hx,de]
      exact hne
    · rw [hx,dn]
      exact hne.symm
  rw [parity_formula hD h]
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    exact ⟨fun _ => hk,fun _ => rfl⟩
  · rw [if_neg hk]
    exact ⟨fun hh => (moves hh).elim,fun hh => (hk hh).elim⟩

/-- Read R x y k as existence of a generic path with exactly k crossings
between the two classes. These inputs belong to the geometric proof:
Smale connectivity, the crossing formula on unpointed classes, and the
one-event four-sphere test. The separation e ≠ n comes from eversion. -/
theorem classification (R : X → X → Nat → Prop) {e n : X} (hne : e ≠ n)
    (hD : Invol D) (conn : ∀ y, ∃ k, R e y k)
    (trace : ∀ x y k, R x y k → Events D k x y)
    (one : ∀ x, R x (D x) 1) :
    (∀ x, x = e ∨ x = n) ∧
    (∀ x y k, R x y k → (x = y ↔ k % 2 = 0)) ∧
    (∀ x y, x ≠ y → R x y 1 ∧ ∀ k, R x y k → 1 ≤ k) := by
  have reach (y) : ∃ k, Events D k e y := by
    obtain ⟨k,hk⟩ := conn y
    exact ⟨k,trace e y k hk⟩
  obtain ⟨de,dn,two,par⟩ := two_classes hne hD reach
  refine ⟨two,fun x y k h => par _ _ _ (trace x y k h),?_⟩
  intro x y hxy
  have eq : D x = y := by
    rcases two x with hx|hx <;> rcases two y with hy|hy
    · exact (hxy (hx.trans hy.symm)).elim
    · rw [hx,hy,de]
    · rw [hx,hy,dn]
    · exact (hxy (hx.trans hy.symm)).elim
  refine ⟨eq ▸ one x,?_⟩
  intro k h
  have hodd : k % 2 ≠ 0 := fun hk => hxy ((par x y k (trace x y k h)).mpr hk)
  omega

end InsertionRelations

#print axioms InsertionRelations.four
#print axioms InsertionRelations.ten
#print axioms InsertionRelations.pointed
#print axioms InsertionRelations.two_classes
#print axioms InsertionRelations.classification
