import LocalMove
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The test spheres and their discriminant

The coordinates and squared lengths are Euclidean. The product topology on
the coordinate triples is convenient for differentiability. The labels in
this part are arbitrary real numbers. The computations apply to any order
of the three retained labels.
-/

noncomputable section
namespace TestSpheres

abbrev Pt := FixedFoot.Point
abbrev Param := ℝ × ℝ
abbrev Three := Fin 3 → ℝ
abbrev Four := Fin 4 → ℝ

def sq (X : Pt) := X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2
def dot (X Y : Pt) := X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2
def center (z : ℝ) : Pt := (z, z ^ 2, -z ^ 3)
def radiusSq (p : Param) (z : ℝ) := sq (center z) + p.1 + p.2 * z ^ 4

/-- Signed squared-distance residual. Positive means exterior, independently
of how a sphere is oriented. -/
def residual (p : Param) (X : Pt) (z : ℝ) :=
  sq X - p.1 - 2 * X.1 * z - 2 * X.2.1 * z ^ 2 + 2 * X.2.2 * z ^ 3 - p.2 * z ^ 4

theorem residual_distance (p : Param) (X : Pt) (z : ℝ) :
    residual p X z = sq (X - center z) - radiusSq p z := by
  simp only [residual, radiusSq, center, sq, Prod.fst_sub, Prod.snd_sub]
  ring

theorem sq_smul (v : ℝ) (X : Pt) : sq (v • X) = v ^ 2 * sq X := by
  simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem sq_add (V W : Pt) : sq (V + W) = sq V + 2 * dot V W + sq W := by
  simp only [sq, dot, Prod.fst_add, Prod.snd_add]
  ring

def triple (T : Three) (p : Param) (X : Pt) := ∀ j, residual p X (T j) = 0
def quadruple (I : Four) (p : Param) (X : Pt) := ∀ j, residual p X (I j) = 0

def sum3 (T : Three) := T 0 + T 1 + T 2
def pairs3 (T : Three) := T 0 * T 1 + T 0 * T 2 + T 1 * T 2
def prod3 (T : Three) := T 0 * T 1 * T 2
def factors3 (T : Three) (z : ℝ) := (z - T 0) * (z - T 1) * (z - T 2)

/-- Direction of the line through the two triple points. -/
def direction (T : Three) : Pt := (-pairs3 T / 2, sum3 T / 2, 1 / 2)

/-- Four-sphere intersection vector divided by the parameter v. -/
def coeff (T : Three) (d : ℝ) : Pt :=
  (-(prod3 T + d * pairs3 T) / 2, (pairs3 T + d * sum3 T) / 2, (sum3 T + d) / 2)

def curve (T : Three) (d v : ℝ) := v * (prod3 T * d) + v ^ 2 * sq (coeff T d)
def position (T : Three) (d v A : ℝ) := v • coeff T d + A • direction T
def linear (T : Three) (d v : ℝ) := prod3 T + 2 * v * dot (coeff T d) (direction T)
def quad (T : Three) := sq (direction T)

theorem quad_pos (T : Three) : 0 < quad T := by
  unfold quad sq direction
  dsimp
  positivity

variable {T : Three} {d v A : ℝ} {p : Param} {X : Pt}

theorem factors3_zero (T : Three) (i : Fin 3) : factors3 T (T i) = 0 := by
  fin_cases i <;> simp [factors3]

theorem factors3_ne (h : ∀ j, d ≠ T j) : factors3 T d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h 0)) (sub_ne_zero.mpr (h 1)))
    (sub_ne_zero.mpr (h 2))

private theorem quadratic_rigidity {e f g : ℝ} (hT : Function.Injective T)
    (h : ∀ j, e + f * T j + g * (T j) ^ 2 = 0) :
    e = 0 ∧ f = 0 ∧ g = 0 := by
  have step (j : Fin 3) (hj : j ≠ 0) : f + g * (T j + T 0) = 0 := by
    apply (mul_eq_zero.mp (show (T j - T 0) * (f + g * (T j + T 0)) = 0 by
      linear_combination h j - h 0)).resolve_left
    exact sub_ne_zero.mpr (hT.ne hj)
  have g0 : g = 0 := by
    apply (mul_eq_zero.mp (show (T 1 - T 2) * g = 0 by
      linear_combination step 1 (by decide) - step 2 (by decide))).resolve_left
    exact sub_ne_zero.mpr (hT.ne (by decide))
  have f0 : f = 0 := by simpa [g0] using step 1 (by decide)
  exact ⟨by simpa [f0,g0] using h 0, f0, g0⟩

/-- Polynomial division with explicit remainder, including v = 0. -/
private theorem remainder (T : Three) (d : ℝ) (p : Param) (X : Pt) (z : ℝ)
    (hA : A = 2 * X.2.2 - p.2 * (sum3 T + d)) :
    residual p X z =
      (-p.2 * (z - d) + A) * factors3 T z +
      ((sq X - p.1 + p.2 * (prod3 T * d) + A * prod3 T) +
      (-2 * (X.1 - (position T d p.2 A).1)) * z +
      (-2 * (X.2.1 - (position T d p.2 A).2.1)) * z ^ 2) := by
  subst A
  simp only [residual, factors3, position, coeff, direction, prod3, sum3, pairs3,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

theorem position_residual (T : Three) (d : ℝ) (p : Param) (A z : ℝ) :
    residual p (position T d p.2 A) z =
      (-p.2 * (z - d) + A) * factors3 T z +
        (curve T d p.2 - p.1 + A * (linear T d p.2 + A * quad T)) := by
  rw [remainder T d p _ z (A := A) (by
    simp only [position, coeff, direction, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    ring)]
  unfold position
  rw [sq_add, sq_smul, sq_smul]
  simp only [curve, linear, quad, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem triple_iff (hT : Function.Injective T) (d : ℝ) :
    triple T p X ↔ ∃ A, X = position T d p.2 A ∧
      p.1 - curve T d p.2 = A * (linear T d p.2 + A * quad T) := by
  constructor
  · intro h
    let A := 2 * X.2.2 - p.2 * (sum3 T + d)
    have hz (j : Fin 3) := remainder T d p X (T j) (A := A) rfl
    simp only [h _, factors3_zero, mul_zero, zero_add] at hz
    obtain ⟨_, hx, hy⟩ := quadratic_rigidity hT (fun j => (hz j).symm)
    have hX : X = position T d p.2 A := by
      apply Prod.ext
      · linarith only [hx]
      apply Prod.ext
      · linarith only [hy]
      simp only [position, A, coeff, direction, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      ring
    refine ⟨A,hX,?_⟩
    have h0 := h 0
    rw [hX, position_residual, factors3_zero, mul_zero, zero_add] at h0
    linarith only [h0]
  · rintro ⟨A,rfl,h⟩ j
    rw [position_residual, factors3_zero, mul_zero, zero_add]
    linarith only [h]

/-- Residual at every label on a triple, including the omitted one. -/
theorem triple_factor
    (h : p.1 - curve T d p.2 = A * (linear T d p.2 + A * quad T)) (z : ℝ) :
    residual p (position T d p.2 A) z = (-p.2 * (z - d) + A) * factors3 T z := by
  rw [position_residual]
  linarith only [h]

theorem discriminant (hT : Function.Injective T) (hd : ∀ j, d ≠ T j) :
    triple T p X ∧ residual p X d = 0 ↔
      X = p.2 • coeff T d ∧ p.1 = curve T d p.2 := by
  rw [triple_iff hT d]
  constructor
  · rintro ⟨⟨A,rfl,h⟩,he⟩
    rw [triple_factor h, sub_self, mul_zero, zero_add] at he
    have h0 := (mul_eq_zero.mp he).resolve_right (factors3_ne hd)
    subst A
    simp [position] at h ⊢
    exact sub_eq_zero.mp h
  · rintro ⟨rfl,h⟩
    have h0 : p.1 - curve T d p.2 = 0 * (linear T d p.2 + 0 * quad T) := by simp [h]
    refine ⟨⟨0,by simp [position], h0⟩,?_⟩
    simpa [position] using triple_factor h0 d

theorem fourth_factor (T : Three) (d v z : ℝ) :
    residual (curve T d v,v) (v • coeff T d) z = -v * (z - d) * factors3 T z := by
  have h : (curve T d v,v).1 - curve T d v = 0 * (linear T d v + 0 * quad T) := by simp
  simpa [position] using triple_factor (p := (curve T d v,v)) h z

end TestSpheres
