import SmaleData
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# Oriented triples in three-space

The determinant of a continuous linear map is read in the fixed
orthonormal coordinate basis. All the algebra below is on actual
Euclidean vectors, including the orthogonality and volume identities.
-/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ
namespace Orthogonalize


def basis (i : Fin 3) : V := EuclideanSpace.single i 1

@[simp] theorem basis_apply (i j : Fin 3) : basis i j = if j = i then 1 else 0 := by
  simp [basis,PiLp.single_apply]

theorem expansion (A : Mat) (v : V) :
    A v = v 0 • A (basis 0) + v 1 • A (basis 1) + v 2 • A (basis 2) := by
  rw [← map_smul A,← map_smul A,← map_smul A,← map_add,← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

theorem dot (u v : V) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three,mul_comm]

theorem unit_sphere (x : S) : ⟪x.val,x.val⟫ = 1 := by
  have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [real_inner_self_eq_norm_sq,h,one_pow]

theorem unit_sum (x : S) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  simpa only [dot,sq] using unit_sphere x

def triple (a b c : ℝ) : V := a • basis 0 + b • basis 1 + c • basis 2

@[simp] theorem triple_zero (a b c : ℝ) : triple a b c 0 = a := by simp [triple]
@[simp] theorem triple_one (a b c : ℝ) : triple a b c 1 = b := by simp [triple]
@[simp] theorem triple_two (a b c : ℝ) : triple a b c 2 = c := by simp [triple]

def wedge (u v : V) :=
  triple (u 1*v 2-u 2*v 1) (u 2*v 0-u 0*v 2) (u 0*v 1-u 1*v 0)

def volume (u v w : V) := ⟪wedge u v,w⟫

@[simp] theorem wedge_left (u v : V) : ⟪wedge u v,u⟫ = 0 := by
  simp [dot,wedge]
  ring

@[simp] theorem wedge_right (u v : V) : ⟪wedge u v,v⟫ = 0 := by
  simp [dot,wedge]
  ring

@[simp] theorem left_wedge (u v : V) : ⟪u,wedge u v⟫ = 0 := by
  rw [real_inner_comm,wedge_left]

@[simp] theorem right_wedge (u v : V) : ⟪v,wedge u v⟫ = 0 := by
  rw [real_inner_comm,wedge_right]

@[simp] theorem wedge_self (u : V) : wedge u u = 0 := by
  ext i
  fin_cases i <;> simp [wedge,mul_comm]

@[simp] theorem wedge_zero (u : V) : wedge u 0 = 0 := by
  ext i
  fin_cases i <;> simp [wedge]

@[simp] theorem zero_wedge (v : V) : wedge 0 v = 0 := by
  ext i
  fin_cases i <;> simp [wedge]

theorem wedge_swap (u v : V) : wedge v u = -wedge u v := by
  ext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_add_left (u v w : V) : wedge (u+v) w = wedge u w + wedge v w := by
  ext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_add_right (u v w : V) : wedge u (v+w) = wedge u v + wedge u w := by
  ext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_smul_left (c : ℝ) (u v : V) : wedge (c • u) v = c • wedge u v := by
  ext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_smul_right (c : ℝ) (u v : V) : wedge u (c • v) = c • wedge u v := by
  ext i
  fin_cases i <;> simp [wedge] <;> ring

theorem wedge_sq (u v : V) : ⟪wedge u v,wedge u v⟫ = ⟪u,u⟫*⟪v,v⟫ - ⟪u,v⟫^2 := by
  simp only [wedge,dot,triple_zero,triple_one,triple_two]
  ring

theorem volume_cycle (u v w : V) : volume u v w = volume v w u := by
  simp [volume,wedge,dot]
  ring

theorem wedge_nonzero {u v : V}
    (h : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) : wedge u v ≠ 0 := by
  intro he
  have h₁ : u 1*v 2-u 2*v 1 = 0 := by
    simpa [wedge] using congrArg (fun w : V => w 0) he
  have h₂ : u 2*v 0-u 0*v 2 = 0 := by
    simpa [wedge] using congrArg (fun w : V => w 1) he
  have h₃ : u 0*v 1-u 1*v 0 = 0 := by
    simpa [wedge] using congrArg (fun w : V => w 2) he
  have hu : u = 0 := by
    ext i
    rw [PiLp.zero_apply]
    apply (h (-(v i)) (u i) _).2
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  exact one_ne_zero (h 1 0 (by simp [hu])).1

theorem det_formula (A : Mat) :
    A.det = volume (A (basis 0)) (A (basis 1)) (A (basis 2)) := by
  let E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix E,Matrix.det_fin_three]
  have h (i j : Fin 3) : LinearMap.toMatrix E E A.toLinearMap i j = A (basis j) i := by
    rw [LinearMap.toMatrix_apply]
    simp [E,basis]
  simp only [h,volume,dot,wedge,triple_zero,triple_one,triple_two]
  ring

theorem det_zero_iff {A : Mat} : A.det = 0 ↔ ¬ Injective A := by
  change A.toLinearMap.det = 0 ↔ ¬ Injective A.toLinearMap
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot,Ne,LinearMap.ker_eq_bot]

theorem injective_of_pos {A : Mat} (ha : 0 < A.det) : Injective A := by
  by_contra h
  exact ha.ne' (det_zero_iff.mpr h)

def put (i : Fin 3) : V →L[ℝ] Mat :=
  ContinuousLinearMap.smulRightL ℝ V V (EuclideanSpace.proj i)

def cols (u v w : V) : Mat := put 0 u + put 1 v + put 2 w

theorem cols_apply (u v w p : V) : cols u v w p = p 0 • u + p 1 • v + p 2 • w := rfl

@[simp] theorem cols_zero (u v w : V) : cols u v w (basis 0) = u := by simp [cols_apply]
@[simp] theorem cols_one (u v w : V) : cols u v w (basis 1) = v := by simp [cols_apply]
@[simp] theorem cols_two (u v w : V) : cols u v w (basis 2) = w := by simp [cols_apply]

theorem det_cols (u v w : V) : (cols u v w).det = volume u v w := by
  rw [det_formula,cols_zero,cols_one,cols_two]

end Orthogonalize
end SphereQ
end
