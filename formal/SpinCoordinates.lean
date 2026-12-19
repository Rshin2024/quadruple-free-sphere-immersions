import SmaleData
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean coordinates of orientation-preserving isometries

The matrix used below is the matrix of the given continuous linear
map in the canonical orthonormal basis. Orthogonality and the sign of
the actual determinant imply the cofactor identities.
-/

noncomputable section
open Matrix
open scoped ContDiff RealInnerProductSpace
namespace SphereQ.SpinData

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev End (n : ℕ) := E n →L[ℝ] E n
abbrev Rows (n : ℕ) := Fin n → Fin n → ℝ
abbrev ArrayM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def basis (n : ℕ) := PiLp.basisFun 2 ℝ (Fin n)

def entries {n : ℕ} (A : End n) : ArrayM n :=
  LinearMap.toMatrix (basis n) (basis n) A.toLinearMap

def realize (n : ℕ) : Rows n →L[ℝ] End n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (Matrix.of M))
    map_add' := by
      intro M N
      change LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (Matrix.of M + Matrix.of N)) = _
      rw [map_add,map_add]
    map_smul' := by
      intro c M
      change LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (c • Matrix.of M)) = _
      rw [map_smul,map_smul]
      rfl }

variable {n : ℕ} {A : Mat}

theorem entries_realize (M : Rows n) : entries (realize n M) = Matrix.of M := by
  change LinearMap.toMatrix (basis n) (basis n) (Matrix.toLpLin 2 2 (Matrix.of M)) = _
  rw [Matrix.toLpLin_eq_toLin]
  exact LinearMap.toMatrix_toLin _ _ _

theorem entries_apply (B : End n) (i j : Fin n) :
    entries B i j = B (EuclideanSpace.single j 1) i := by
  rw [entries,LinearMap.toMatrix_apply,basis,PiLp.basisFun_repr,PiLp.basisFun_apply]
  rfl

theorem entries_injective (n : ℕ) : Function.Injective (entries (n := n)) := by
  intro B C h
  have he : B.toLinearMap = C.toLinearMap := (LinearMap.toMatrix (basis n) (basis n)).injective h
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun he x

theorem entries_identity (n : ℕ) : entries (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  rw [entries_apply,ContinuousLinearMap.id_apply,PiLp.single_apply,Matrix.one_apply]

theorem entries_det (B : End n) : (entries B).det = B.det :=
  LinearMap.det_toMatrix (basis n) B.toLinearMap

theorem realize_apply (M : Rows n) (x : E n) :
    (realize n M x).ofLp = Matrix.of M *ᵥ x.ofLp := by
  change (Matrix.toLpLin 2 2 (Matrix.of M) x).ofLp = _
  rw [Matrix.toLpLin_apply]

theorem entries_smooth (i j : Fin n) :
    ContDiff ℝ ∞ (fun B : End n => entries B i j) := by
  simp_rw [entries_apply]
  exact (EuclideanSpace.proj i).contDiff.comp
    (show ContDiff ℝ ∞ (fun B : End n => B (EuclideanSpace.single j 1)) from
      contDiff_id.clm_apply contDiff_const)

theorem realize_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : F → Rows n) (h : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) :
    ContDiff ℝ ∞ (fun x => realize n (M x)) :=
  (realize n).contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr (h i))

theorem rotation_orthogonal (h : Rot A) : (entries A)ᵀ * entries A = 1 := by
  ext i j
  have he := h.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left,PiLp.single_apply,
    EuclideanSpace.inner_eq_star_dotProduct] at he
  simp only [Matrix.mul_apply,Matrix.transpose_apply,entries_apply,Matrix.one_apply]
  simpa [dotProduct,mul_comm] using he

theorem rotation_det (h : Rot A) : (entries A).det = 1 := by
  have hm := congrArg Matrix.det (rotation_orthogonal h)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hm
  have hd : 0 < (entries A).det := by rw [entries_det]; exact h.2
  nlinarith

theorem rotation_cofactors (h : Rot A) : (entries A).adjugate = (entries A)ᵀ := by
  calc
    _ = ((entries A)ᵀ * entries A) * (entries A).adjugate := by
      rw [rotation_orthogonal h,one_mul]
    _ = _ := by rw [mul_assoc,Matrix.mul_adjugate,rotation_det h,one_smul,mul_one]

theorem rotation_norm (h : Rot A) :
    ∑ i : Fin 3, ∑ j : Fin 3, (entries A i j) ^ 2 = 3 := by
  rw [Finset.sum_comm]
  have hc (j : Fin 3) : ∑ i : Fin 3, (entries A i j) ^ 2 = 1 := by
    have he := congrArg (fun M : ArrayM 3 => M j j) (rotation_orthogonal h)
    simpa [Matrix.mul_apply,pow_two] using he
  simp [hc]

end SphereQ.SpinData
