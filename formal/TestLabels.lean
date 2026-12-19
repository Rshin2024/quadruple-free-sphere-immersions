import TestPolynomial
import Mathlib.Data.Fin.VecNotation

/-!
# Ordered deletion and the five concrete discriminants
-/

noncomputable section
namespace TestSpheres

/-- Zero-based index, one-based real label. -/
def z (i : Fin 5) : ℝ := i.val + 1
def labels (i : Fin 5) : Four := z ∘ i.succAbove
def retained (I : Four) (k : Fin 4) : Three := I ∘ k.succAbove

theorem z_strict : StrictMono z := by
  intro i j h
  exact add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from h)) 1

theorem z_bounds (i : Fin 5) : 1 ≤ z i ∧ z i ≤ 5 := by
  fin_cases i <;> norm_num [z]

theorem labels_strict (i : Fin 5) : StrictMono (labels i) :=
  z_strict.comp (Fin.strictMono_succAbove i)

theorem labels_pos (i : Fin 5) (j : Fin 4) : 0 < labels i j :=
  lt_of_lt_of_le zero_lt_one (z_bounds _).1

theorem retained_strict {I : Four} (hI : StrictMono I) (k : Fin 4) :
    StrictMono (retained I k) := hI.comp (Fin.strictMono_succAbove k)

theorem retained_pos {I : Four} (hI : ∀ j, 0 < I j) (k : Fin 4) :
    ∀ j, 0 < retained I k j := fun _ => hI _

theorem omitted_ne {I : Four} (hI : Function.Injective I) (k : Fin 4) :
    ∀ j, I k ≠ retained I k j := fun j => hI.ne (Fin.succAbove_ne k j).symm

theorem retained0 (I : Four) : retained I 0 = ![I 1,I 2,I 3] := by
  funext j; fin_cases j <;> rfl
theorem retained1 (I : Four) : retained I 1 = ![I 0,I 2,I 3] := by
  funext j; fin_cases j <;> rfl
theorem retained2 (I : Four) : retained I 2 = ![I 0,I 1,I 3] := by
  funext j; fin_cases j <;> rfl
theorem retained3 (I : Four) : retained I 3 = ![I 0,I 1,I 2] := by
  funext j; fin_cases j <;> rfl

def vertex (I : Four) : Pt := coeff (retained I 0) (I 0)
def slope (I : Four) := prod3 (retained I 0) * I 0
def disc (I : Four) (v : ℝ) := v * slope I + v ^ 2 * sq (vertex I)
def factors4 (I : Four) (w : ℝ) := (w - I 0) * factors3 (retained I 0) w

theorem coeff_eq (I : Four) (k : Fin 4) : coeff (retained I k) (I k) = vertex I := by
  fin_cases k <;> simp [vertex,retained0,retained1,retained2,retained3,coeff,
    prod3,pairs3,sum3] <;> split_ands <;> ring

theorem curve_eq (I : Four) (k : Fin 4) (v : ℝ) : curve (retained I k) (I k) v = disc I v := by
  rw [curve, coeff_eq]
  have hp : prod3 (retained I k) * I k = slope I := by
    fin_cases k <;> simp [slope,retained0,retained1,retained2,retained3,prod3] <;> ring
  rw [hp]
  rfl

theorem quadruple_split (I : Four) (p : Param) (X : Pt) (k : Fin 4) :
    quadruple I p X ↔ triple (retained I k) p X ∧ residual p X (I k) = 0 := by
  constructor
  · intro h
    exact ⟨fun _ => h _,h k⟩
  · rintro ⟨ht,hk⟩ j
    by_cases hj : j = k
    · exact hj.symm ▸ hk
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact ht l

/-- Both directions of the four-sphere test, with uniqueness of its
spatial point. No smallness or nonvanishing of either parameter is needed. -/
theorem quadruple_iff {I : Four} (hI : Function.Injective I) (p : Param) (X : Pt) :
    quadruple I p X ↔ X = p.2 • vertex I ∧ p.1 = disc I p.2 := by
  rw [quadruple_split I p X 0]
  exact discriminant (hI.comp Fin.succAbove_right_injective) (omitted_ne hI 0)

theorem event_factor (I : Four) (v w : ℝ) :
    residual (disc I v,v) (v • vertex I) w = -v * factors4 I w := by
  unfold factors4
  rw [← mul_assoc]
  exact fourth_factor (retained I 0) (I 0) v w

theorem cubic_no_quadruple {I : Four} (hI : Function.Injective I) {u : ℝ}
    (hu : u ≠ 0) (X : Pt) : ¬quadruple I (u,0) X := by
  rw [quadruple_iff hI]
  simp [disc,hu]

/-- The two ascending omissions in a departure slice. The Boolean is
true for increasing u, hence departure on the negative side of the curve. -/
def eligible (s : Bool) (k : Fin 4) : Prop := k.val % 2 = if s then 0 else 1

instance (s : Bool) (k : Fin 4) : Decidable (eligible s k) := by unfold eligible; infer_instance

theorem eligibility_pairs (k : Fin 4) :
    (eligible true k ↔ k = 0 ∨ k = 2) ∧ (eligible false k ↔ k = 1 ∨ k = 3) := by
  fin_cases k <;> decide

theorem factors3_sign {I : Four} (hI : StrictMono I) (k : Fin 4) :
    (factors3 (retained I k) (I k) < 0 ↔ eligible true k) ∧
    (0 < factors3 (retained I k) (I k) ↔ eligible false k) := by
  have h01 := sub_neg.mpr (hI (show 0 < 1 by decide))
  have h02 := sub_neg.mpr (hI (show 0 < 2 by decide))
  have h03 := sub_neg.mpr (hI (show 0 < 3 by decide))
  have h12 := sub_neg.mpr (hI (show 1 < 2 by decide))
  have h13 := sub_neg.mpr (hI (show 1 < 3 by decide))
  have h23 := sub_neg.mpr (hI (show 2 < 3 by decide))
  have h10 := sub_pos.mpr (hI (show 0 < 1 by decide))
  have h20 := sub_pos.mpr (hI (show 0 < 2 by decide))
  have h21 := sub_pos.mpr (hI (show 1 < 2 by decide))
  have h30 := sub_pos.mpr (hI (show 0 < 3 by decide))
  have h31 := sub_pos.mpr (hI (show 1 < 3 by decide))
  have h32 := sub_pos.mpr (hI (show 2 < 3 by decide))
  rw [(eligibility_pairs k).1, (eligibility_pairs k).2]
  fin_cases k
  · have h := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h01 h02) h03
    simp [retained0, factors3, h, not_lt.mpr h.le]
  · have h := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h10 h12) h13
    simp [retained1, factors3, h, not_lt.mpr h.le]
  · have h := mul_neg_of_pos_of_neg (mul_pos h20 h21) h23
    simp [retained2, factors3, h, not_lt.mpr h.le]
  · have h := mul_pos (mul_pos h30 h31) h32
    simp [retained3, factors3, h, not_lt.mpr h.le]

theorem labels0 : labels 0 = ![z 1,z 2,z 3,z 4] := by funext j; fin_cases j <;> rfl
theorem labels1 : labels 1 = ![z 0,z 2,z 3,z 4] := by funext j; fin_cases j <;> rfl
theorem labels2 : labels 2 = ![z 0,z 1,z 3,z 4] := by funext j; fin_cases j <;> rfl
theorem labels3 : labels 3 = ![z 0,z 1,z 2,z 4] := by funext j; fin_cases j <;> rfl
theorem labels4 : labels 4 = ![z 0,z 1,z 2,z 3] := by funext j; fin_cases j <;> rfl

/-- Exact coefficients of the discriminants and the fifth-sheet test. -/
theorem data_five (i : Fin 5) :
    slope (labels i) = ![120,60,40,30,24] i ∧
    sq (vertex (labels i)) = ![28953/4,15099/4,8629/4,5523/4,3825/4] i ∧
    factors4 (labels i) (z i) = ![24,-6,4,-6,24] i := by
  fin_cases i <;>
    simp [labels0,labels1,labels2,labels3,labels4,slope,vertex,retained0,prod3,
      coeff,sq,pairs3,sum3,z,factors4,factors3] <;> norm_num

theorem slope_formula (i : Fin 5) : slope (labels i) = 120 / z i := by
  rw [(data_five i).1]
  fin_cases i <;> norm_num [z]

end TestSpheres
