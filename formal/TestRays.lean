import TestLabels
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Upward access and descending axes

A single quadratic calculation treats passage through a fifth sheet
and exit through a larger sphere on a descending line. The clearance
estimate for doubles holds throughout a whole region containing the
descending cylinders, uniformly in their depths and in the parameter u.
-/

noncomputable section
namespace TestSpheres
open Filter Topology

def up (X : Pt) (t : ℝ) : Pt := (X.1,X.2.1,X.2.2 + t)
def corridor (X : Pt) : Prop := |X.1| < 1/4 ∧ |X.2.1| < 1/4
def nearAxis (X : Pt) : Prop := corridor X ∧ -1 < X.2.2

def axis (i : Fin 5) (w : ℝ) : Pt := (z i,(z i)^2,w)
def radius (p : Param) (i : Fin 5) := Real.sqrt (radiusSq p (z i))
def pole (p : Param) (i : Fin 5) : Pt := axis i (-(z i)^3 - radius p i)
def down (p : Param) (i : Fin 5) (t : ℝ) : Pt := up (pole p i) (-t)

def lowerRegion (X : Pt) : Prop := 1/2 ≤ X.1 ∧ 1/2 ≤ X.2.1 ∧ X.2.2 ≤ 0

variable {p : Param} {i j : Fin 5} {X : Pt} {t a b w : ℝ}

theorem z_pow (i : Fin 5) : 1 ≤ z i ^ 2 ∧ 1 ≤ z i ^ 3 ∧ z i ^ 4 ≤ 625 := by
  fin_cases i <;> norm_num [z]

theorem z_gap (h : i < j) : 1 ≤ z j - z i := by
  have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold z
  linarith

theorem z_pos (i : Fin 5) : 0 < z i := zero_lt_one.trans_le (z_bounds i).1

theorem rise_formula (p : Param) (X : Pt) (w t : ℝ) :
    residual p (up X t) w = residual p X w + t ^ 2 + 2 * (X.2.2 + w ^ 3) * t := by
  simp only [up,residual,sq]
  ring

theorem rise_derivative (p : Param) (X : Pt) (w t : ℝ) :
    HasDerivAt (fun s => residual p (up X s) w) (2 * (X.2.2 + t + w ^ 3)) t := by
  simp_rw [rise_formula]
  convert ((hasDerivAt_const t (residual p X w)).add ((hasDerivAt_id' t).pow 2)).add
    ((hasDerivAt_id' t).const_mul (2 * (X.2.2 + w ^ 3))) using 1 <;> first | rfl | ring

theorem rise_strict (p : Param) (hX : -1 < X.2.2) (hw : 1 ≤ w) :
    StrictMonoOn (fun t => residual p (up X t) w) (Set.Ici 0) := by
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw
  intro t ht s _ hts
  change 0 ≤ t at ht
  have hs := ht.trans_lt hts
  simp only [rise_formula]
  nlinarith [mul_pos (show 0 < X.2.2 + w ^ 3 by linarith) (sub_pos.mpr hts)]

theorem exterior_above (hX : -1 < X.2.2) (hw : 1 ≤ w) (h : 0 ≤ residual p X w)
    (ht : 0 < t) : 0 < residual p (up X t) w := by
  have he := rise_strict p hX hw (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht.le) ht
  exact lt_of_le_of_lt (by simpa [up] using h) he

/-- Starting in the interior, the positive ray has exactly one exit.
The derivative at that exit has positive sign even if the ray first
moves deeper into the ball. -/
theorem quadratic_exit (ha : a < 0) (b : ℝ) :
    ∃ t, 0 < t ∧ a + t^2 + 2*b*t = 0 ∧ 0 < t + b ∧
      (∀ s, 0 ≤ s → (a + s^2 + 2*b*s = 0 ↔ s = t)) ∧
      (∀ s, 0 ≤ s → s < t → a + s^2 + 2*b*s < 0) ∧
      (∀ s, t < s → 0 < a + s^2 + 2*b*s) := by
  let u := Real.sqrt (b^2-a)
  have hsq : u^2 = b^2-a := Real.sq_sqrt (by nlinarith)
  have hu : |b| < u := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,hsq]
    linarith
  have hm := abs_lt.mp hu
  have hf (s : ℝ) : a + s^2 + 2*b*s = (s - (u-b)) * (s + (u+b)) := by
    nlinarith only [hsq]
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < s + (u+b) := by linarith
  refine ⟨u-b,by linarith,by nlinarith,by linarith,?_,?_,?_⟩
  · intro s hs
    rw [hf,mul_eq_zero,or_iff_left (hp s hs).ne',sub_eq_zero]
  · intro s hs hst
    rw [hf]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hst) (hp s hs)
  · intro s hst
    rw [hf]
    exact mul_pos (sub_pos.mpr hst) (hp s (by linarith))

theorem rising_exit (h : residual p X w < 0) :
    ∃ t, 0 < t ∧ residual p (up X t) w = 0 ∧
      (∃ m, 0 < m ∧ HasDerivAt (fun s => residual p (up X s) w) m t) ∧
      (∀ s, 0 ≤ s → (residual p (up X s) w = 0 ↔ s = t)) ∧
      (∀ s, 0 ≤ s → s < t → residual p (up X s) w < 0) ∧
      (∀ s, t < s → 0 < residual p (up X s) w) := by
  obtain ⟨t,ht,he,hb,hu,hl,hh⟩ := quadratic_exit h (X.2.2 + w^3)
  refine ⟨t,ht,by rw [rise_formula]; exact he,
    ⟨_,by linarith,rise_derivative p X w t⟩,?_,?_,?_⟩
  · simpa only [rise_formula] using hu
  · simpa only [rise_formula] using hl
  · simpa only [rise_formula] using hh

theorem step_up_corridor (h : corridor X) (t : ℝ) : corridor (up X t) := h

theorem corridor_clear (h : corridor X) : ¬lowerRegion X := by
  intro hl
  linarith [(abs_lt.mp h.1).2,hl.1]

theorem axis_gap (i : Fin 5) (w : ℝ) :
    2 ≤ (axis i w).1 ^ 2 + (axis i w).2.1 ^ 2 := by
  dsimp [axis]
  linarith [(z_pow i).1,one_le_pow₀ (n := 2) (z_pow i).1]

theorem axis_disjoint (h : i ≠ j) (a b : ℝ) : axis i a ≠ axis j b := by
  intro he
  exact z_strict.injective.ne h (congrArg Prod.fst he)

theorem lower_gap (hv : |p.2| ≤ 1/1000) (hX : lowerRegion X) (h : i < j) :
    residual p X (z j) + 1/3 < residual p X (z i) := by
  obtain ⟨hx,hy,hz⟩ := hX
  have h1 := z_gap h
  have h2 := pow_le_pow_left₀ (z_pos i).le (z_strict h).le 2
  have h3 := pow_le_pow_left₀ (z_pos i).le (z_strict h).le 3
  have h4 := pow_le_pow_left₀ (z_pos i).le (z_strict h).le 4
  have hw := (abs_le.mp hv).1
  have hv4 := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h4)
  unfold residual
  linarith [mul_le_mul h1 hx (by norm_num) (by linarith),
    mul_nonneg (show 0 ≤ X.2.1 by linarith) (sub_nonneg.mpr h2),
    mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr h3),hv4,
    (z_pow j).2.2,pow_nonneg (z_pos i).le 4]

theorem lower_order (hv : |p.2| ≤ 1/1000) (hX : lowerRegion X) (h : i < j) :
    residual p X (z j) < residual p X (z i) := by
  linarith [lower_gap hv hX h]

theorem no_lower_double (hv : |p.2| ≤ 1/1000) (hX : lowerRegion X)
    (hi : residual p X (z i) = 0) (hj : residual p X (z j) = 0) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · linarith [lower_order hv hX h]
  · exact h
  · linarith [lower_order hv hX h]

theorem pole_height (p : Param) (i : Fin 5) : (pole p i).2.2 ≤ -1 := by
  dsimp [pole,axis,radius]
  linarith [(z_pow i).2.1,Real.sqrt_nonneg (radiusSq p (z i))]

theorem down_region (p : Param) (i : Fin 5) (ht : 0 ≤ t) : lowerRegion (down p i t) := by
  refine ⟨?_,?_,?_⟩
  · change 1/2 ≤ z i
    linarith [(z_bounds i).1]
  · change 1/2 ≤ z i ^ 2
    linarith [(z_pow i).1]
  · change (pole p i).2.2 + -t ≤ 0
    linarith [pole_height p i]

theorem pole_region (p : Param) (i : Fin 5) : lowerRegion (pole p i) := by
  simpa [down,up] using down_region p i (le_refl 0)

theorem pole_on (h : 0 ≤ radiusSq p (z i)) : residual p (pole p i) (z i) = 0 := by
  rw [residual_distance]
  simp only [pole,axis,sq,center,Prod.fst_sub,Prod.snd_sub,radius]
  linear_combination Real.sq_sqrt h

theorem pole_clear (hv : |p.2| ≤ 1/1000) (h : 0 ≤ radiusSq p (z i))
    (hj : i ≠ j) : residual p (pole p i) (z j) ≠ 0 :=
  fun he => hj (no_lower_double hv (pole_region p i) (pole_on h) he)

theorem descent_formula (p : Param) (i j : Fin 5) (t : ℝ) :
    residual p (down p i t) (z j) = residual p (pole p i) (z j) + t^2 +
      2 * (-((pole p i).2.2 + z j ^ 3)) * t := by
  rw [down,rise_formula]
  ring

theorem descent_derivative (p : Param) (i j : Fin 5) (t : ℝ) :
    HasDerivAt (fun s => residual p (down p i s) (z j))
      (2 * (t - ((pole p i).2.2 + z j ^ 3))) t := by
  simp_rw [descent_formula]
  convert ((hasDerivAt_const t (residual p (pole p i) (z j))).add
    ((hasDerivAt_id' t).pow 2)).add
      ((hasDerivAt_id' t).const_mul (2 * (-((pole p i).2.2 + z j ^ 3)))) using 1 <;> first | rfl | ring

theorem own_exterior (h : 0 ≤ radiusSq p (z i)) (ht : 0 < t) :
    0 < residual p (down p i t) (z i) := by
  rw [descent_formula,pole_on h]
  simp only [pole,axis,radius]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (radiusSq p (z i))) ht.le]

theorem smaller_exterior (hv : |p.2| ≤ 1/1000) (h : 0 ≤ radiusSq p (z i))
    (hj : j < i) (ht : 0 ≤ t) : 0 < residual p (down p i t) (z j) := by
  have he := lower_order hv (down_region p i ht) hj
  rcases ht.eq_or_lt with h0|hp
  · subst t
    simpa [down,up,pole_on h] using he
  exact lt_trans (own_exterior h hp) he

theorem larger_exit (hv : |p.2| ≤ 1/1000) (h : 0 ≤ radiusSq p (z i))
    (hj : i < j) :
    ∃ t, 0 < t ∧ residual p (down p i t) (z j) = 0 ∧
      (down p i t).2.2 < -(z j)^3 ∧
      (∃ m, 0 < m ∧ HasDerivAt (fun s => residual p (down p i s) (z j)) m t) ∧
      (∀ s, 0 ≤ s → (residual p (down p i s) (z j) = 0 ↔ s = t)) ∧
      (∀ s, 0 ≤ s → s < t → residual p (down p i s) (z j) < 0) ∧
      (∀ s, t < s → 0 < residual p (down p i s) (z j)) := by
  have hp := lower_order hv (pole_region p i) hj
  rw [pole_on h] at hp
  obtain ⟨t,ht,he,hb,hu,hl,hh⟩ := quadratic_exit hp (-((pole p i).2.2 + z j ^ 3))
  refine ⟨t,ht,by rw [descent_formula]; exact he,?_,
    ⟨_,by linarith,descent_derivative p i j t⟩,?_,?_,?_⟩
  · dsimp [down,up]
    linarith
  · simpa only [descent_formula] using hu
  · simpa only [descent_formula] using hl
  · simpa only [descent_formula] using hh

end TestSpheres
