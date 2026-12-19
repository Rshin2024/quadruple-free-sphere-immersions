import TestLabels

/-!
# Both branches of a triple and their normal determinants

Division by a cubic reduces the three simultaneous equations to a scalar
quadratic. Completing its square computes both points and the signed
determinant of the three normals at once.
-/

noncomputable section
namespace TestSpheres
open Filter Topology
open scoped ContDiff

def radicand (T : Three) (d : ℝ) (p : Param) :=
  linear T d p.2 ^ 2 + 4 * quad T * (p.1 - curve T d p.2)

def root (T : Three) (d : ℝ) (p : Param) (b : Bool) :=
  ((if b then Real.sqrt (radicand T d p) else -Real.sqrt (radicand T d p)) -
    linear T d p.2) / (2 * quad T)

def branch (T : Three) (d : ℝ) (p : Param) (b : Bool) :=
  position T d p.2 (root T d p b)

def vandermonde (T : Three) := (T 1 - T 0) * (T 2 - T 0) * (T 2 - T 1)
def det (U V W : Pt) :=
  U.1 * (V.2.1 * W.2.2 - V.2.2 * W.2.1) -
  U.2.1 * (V.1 * W.2.2 - V.2.2 * W.1) +
  U.2.2 * (V.1 * W.2.1 - V.2.1 * W.1)
def normalDet (T : Three) (X : Pt) :=
  det (X - center (T 0)) (X - center (T 1)) (X - center (T 2))

variable {T : Three} {d A v : ℝ} {p : Param} {X : Pt}

theorem vandermonde_ne (hT : Function.Injective T) : vandermonde T ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hT.ne (by decide)))
    (sub_ne_zero.mpr (hT.ne (by decide)))) (sub_ne_zero.mpr (hT.ne (by decide)))

theorem normal_formula (T : Three) (X : Pt) :
    normalDet T X = vandermonde T * (prod3 T + 2 * dot X (direction T)) := by
  simp only [normalDet,det,vandermonde,center,Prod.fst_sub,Prod.snd_sub,dot,
    direction,prod3,pairs3,sum3]
  ring

theorem normal_position (T : Three) (d v A : ℝ) :
    normalDet T (position T d v A) = vandermonde T * (linear T d v + 2 * A * quad T) := by
  rw [normal_formula]
  simp only [linear,quad,sq,dot,position,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem complete_square (T : Three) (d : ℝ) (p : Param) (A : ℝ) :
    (linear T d p.2 + 2 * A * quad T) ^ 2 - radicand T d p =
      4 * quad T * (A * (linear T d p.2 + A * quad T) - (p.1 - curve T d p.2)) := by
  unfold radicand
  ring

theorem root_identity (T : Three) (d : ℝ) (p : Param) (b : Bool) :
    linear T d p.2 + 2 * root T d p b * quad T =
      if b then Real.sqrt (radicand T d p) else -Real.sqrt (radicand T d p) := by
  have hq := (quad_pos T).ne'
  unfold root
  field_simp
  ring

theorem root_equation (h : 0 ≤ radicand T d p) (b : Bool) :
    p.1 - curve T d p.2 = root T d p b * (linear T d p.2 + root T d p b * quad T) := by
  have e := complete_square T d p (root T d p b)
  rw [root_identity] at e
  have hsq : (if b then Real.sqrt (radicand T d p) else -Real.sqrt (radicand T d p)) ^ 2 =
      radicand T d p := by cases b <;> simp [Real.sq_sqrt h]
  rw [hsq,sub_self] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero (by norm_num) (quad_pos T).ne'))).symm

theorem root_exhaust (h : p.1 - curve T d p.2 = A * (linear T d p.2 + A * quad T)) :
    0 ≤ radicand T d p ∧ (A = root T d p true ∨ A = root T d p false) := by
  have e := complete_square T d p A
  rw [h,sub_self,mul_zero,sub_eq_zero] at e
  have hq := quad_pos T
  refine ⟨e ▸ sq_nonneg _,?_⟩
  simp only [root,← e,Real.sqrt_sq_eq_abs,if_true,Bool.false_eq_true,if_false]
  rcases le_total 0 (linear T d p.2 + 2*A*quad T) with hp|hn
  · left
    rw [abs_of_nonneg hp,eq_div_iff (by positivity)]
    ring
  · right
    rw [abs_of_nonpos hn,eq_div_iff (by positivity)]
    ring

theorem branch_factor (h : 0 ≤ radicand T d p) (b : Bool) (w : ℝ) :
    residual p (branch T d p b) w = (-p.2 * (w - d) + root T d p b) * factors3 T w :=
  triple_factor (root_equation h b) w

theorem branch_triple (h : 0 ≤ radicand T d p) (b : Bool) :
    triple T p (branch T d p b) := by
  intro j
  rw [branch_factor h, factors3_zero,mul_zero]

/-- Exact solution set, including the case of a negative discriminant. -/
theorem triple_exhaust (hT : Function.Injective T) (d : ℝ) :
    triple T p X ↔ 0 ≤ radicand T d p ∧
      (X = branch T d p true ∨ X = branch T d p false) := by
  constructor
  · intro h
    obtain ⟨A,rfl,e⟩ := (triple_iff hT d).mp h
    obtain ⟨hn,ha|ha⟩ := root_exhaust e
    · exact ⟨hn,.inl (congrArg (position T d p.2) ha)⟩
    · exact ⟨hn,.inr (congrArg (position T d p.2) ha)⟩
  · rintro ⟨hn,rfl|rfl⟩ <;> exact branch_triple hn _

theorem branch_det (T : Three) (d : ℝ) (p : Param) (b : Bool) :
    normalDet T (branch T d p b) = vandermonde T *
      (if b then Real.sqrt (radicand T d p) else -Real.sqrt (radicand T d p)) := by
  rw [branch,normal_position,root_identity]

theorem branch_transverse (hT : Function.Injective T) (h : 0 < radicand T d p) (b : Bool) :
    normalDet T (branch T d p b) ≠ 0 := by
  rw [branch_det]
  apply mul_ne_zero (vandermonde_ne hT)
  cases b <;> simp [(Real.sqrt_pos.mpr h).ne']

theorem branch_distinct (hT : Function.Injective T) (h : 0 < radicand T d p) :
    branch T d p true ≠ branch T d p false := by
  intro he
  have hm := congrArg (normalDet T) he
  rw [branch_det,branch_det] at hm
  have hn := mul_left_cancel₀ (vandermonde_ne hT) hm
  simp only [if_true,Bool.false_eq_true,if_false] at hn
  linarith [Real.sqrt_pos.mpr h]

theorem prod3_pos (hT : ∀ j, 0 < T j) : 0 < prod3 T :=
  mul_pos (mul_pos (hT 0) (hT 1)) (hT 2)

theorem linear_zero (T : Three) (d : ℝ) : linear T d 0 = prod3 T := by simp [linear]

theorem radicand_curve (T : Three) (d v : ℝ) :
    radicand T d (curve T d v,v) = linear T d v ^ 2 := by simp [radicand]

theorem branch_curve (h : 0 < linear T d v) :
    branch T d (curve T d v,v) true = v • coeff T d := by
  simp [branch,root,radicand_curve,Real.sqrt_sq h.le,position]

theorem branch_origin (hT : ∀ j, 0 < T j) (d : ℝ) : branch T d 0 true = 0 := by
  have h := branch_curve (v := 0) (T := T) (d := d) (by rw [linear_zero]; exact prod3_pos hT)
  change branch T d (0,0) true = 0
  simpa [curve] using h

/-- The far point is the reflection in the affine plane through the
three centers: direction is normal to that plane, and the midpoint lies
on it. -/
theorem far_origin (hT : ∀ j, 0 < T j) (d : ℝ) :
    branch T d 0 false = (-prod3 T / quad T) • direction T := by
  have hp := prod3_pos hT
  have hs : radicand T d 0 = prod3 T ^ 2 := by simp [radicand,curve,linear]
  simp only [branch,position,root,hs,Real.sqrt_sq hp.le,Bool.false_eq_true,if_false,
    Prod.snd_zero,linear_zero,zero_smul,zero_add]
  congr 1
  ring

theorem plane_centers (T : Three) (i : Fin 3) :
    dot (center (T i)) (direction T) = -prod3 T / 2 := by
  fin_cases i <;> simp [dot,center,direction,prod3,pairs3,sum3] <;> ring

theorem far_midpoint (hT : ∀ j, 0 < T j) (d : ℝ) (i : Fin 3) :
    dot ((1/2 : ℝ) • branch T d 0 false) (direction T) =
      dot (center (T i)) (direction T) := by
  rw [far_origin hT,plane_centers]
  have hq := (quad_pos T).ne'
  have e : ∀ a : ℝ, dot (a • direction T) (direction T) = a * quad T := by
    intro a
    simp only [dot,quad,sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [smul_smul,e]
  field_simp

theorem linear_smooth (T : Three) (d : ℝ) : ContDiff ℝ ∞ (linear T d) := by
  unfold linear; fun_prop

theorem radicand_smooth (T : Three) (d : ℝ) : ContDiff ℝ ∞ (radicand T d) := by
  unfold radicand linear curve; fun_prop

theorem root_smooth (h : 0 < radicand T d p) (b : Bool) :
    ContDiffAt ℝ ∞ (fun q => root T d q b) p := by
  have hs : ContDiffAt ℝ ∞ (fun q => Real.sqrt (radicand T d q)) p :=
    (Real.contDiffAt_sqrt h.ne').comp p (radicand_smooth T d).contDiffAt
  have hl := linear_smooth T d
  cases b <;> simp only [root,if_true,Bool.false_eq_true,if_false] <;> fun_prop

theorem branch_smooth (h : 0 < radicand T d p) (b : Bool) :
    ContDiffAt ℝ ∞ (fun q => branch T d q b) p := by
  have hs := root_smooth h b
  unfold branch position
  fun_prop

end TestSpheres
