import SpinCoordinates

/-!
# The homogeneous quaternion action and the sign-free recovery matrix

The first component of W is scalar. Coordinates 1, 2 and 3 are the
imaginary components, in that order. No denominator depends on a
coordinate of a quaternion, even at a half turn.
-/

noncomputable section
open Matrix
open scoped ContDiff RealInnerProductSpace

namespace SphereQ
namespace SpinData

def quaternion (q : W) : ArrayM 3 :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2,
     2 * (q 1*q 2 - q 0*q 3), 2 * (q 1*q 3 + q 0*q 2);
     2 * (q 1*q 2 + q 0*q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
     2 * (q 2*q 3 - q 0*q 1);
     2 * (q 1*q 3 - q 0*q 2), 2 * (q 2*q 3 + q 0*q 1),
     q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

def recover (R : ArrayM 3) : ArrayM 4 :=
  !![1 + R 0 0 + R 1 1 + R 2 2, R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1;
     R 2 1 - R 1 2, 1 + R 0 0 - R 1 1 - R 2 2, R 0 1 + R 1 0, R 0 2 + R 2 0;
     R 0 2 - R 2 0, R 0 1 + R 1 0, 1 - R 0 0 + R 1 1 - R 2 2, R 1 2 + R 2 1;
     R 1 0 - R 0 1, R 0 2 + R 2 0, R 1 2 + R 2 1, 1 - R 0 0 - R 1 1 + R 2 2]

theorem norm_coords (q : W) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
  simp only [Real.norm_eq_abs,sq_abs]

theorem quaternion_gram (q : W) :
    (quaternion q)ᵀ * quaternion q = (‖q‖ ^ 2) ^ 2 • (1 : ArrayM 3) := by
  ext i j
  rw [norm_coords]
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem quaternion_det (q : W) : (quaternion q).det = (‖q‖ ^ 2) ^ 3 := by
  rw [norm_coords,Matrix.det_fin_three]
  simp [quaternion]
  ring

theorem recover_symmetric (R : ArrayM 3) (i j : Fin 4) :
    recover R i j = recover R j i := by fin_cases i <;> fin_cases j <;> rfl

theorem recover_trace (R : ArrayM 3) : ∑ i : Fin 4, recover R i i = 4 := by
  simp [Fin.sum_univ_four,recover]
  ring

theorem recover_quaternion {q : W} (hq : ‖q‖ = 1) (i j : Fin 4) :
    recover (quaternion q) i j = 4 * q i * q j := by
  have hq' := norm_coords q
  rw [hq,one_pow] at hq'
  fin_cases i <;> fin_cases j <;> simp [recover,quaternion] <;> nlinarith only [hq']

end SpinData
open SpinData

def spin (q : W) : Mat := realize 3 (quaternion q)
def pick (A : Mat) : LineMap := realize 4 (recover (entries A))

theorem spin_entries (q : W) : entries (spin q) = quaternion q :=
  entries_realize (quaternion q)

theorem pick_entries (A : Mat) : entries (pick A) = recover (entries A) :=
  entries_realize (recover (entries A))

theorem spin_smooth : ContDiff ℝ ∞ spin := by
  apply realize_smooth (n := 3) (fun q => quaternion q)
  intro i j
  have hc (k : Fin 4) : ContDiff ℝ ∞ (fun q : W => q k) := contDiff_euclidean.mp (show ContDiff ℝ ∞ (fun q : W => q) from contDiff_id) k
  fin_cases i <;> fin_cases j <;> simp [quaternion] <;> fun_prop

theorem pick_smooth : ContDiff ℝ ∞ pick := by
  apply realize_smooth (n := 4) (fun A => recover (entries A))
  intro i j
  have hc (k l : Fin 3) : ContDiff ℝ ∞ (fun A : Mat => entries A k l) := entries_smooth k l
  fin_cases i <;> fin_cases j <;> simp [recover] <;> fun_prop

theorem spin_identity : spin identitySpin = ContinuousLinearMap.id ℝ V := by
  apply entries_injective 3
  rw [spin_entries,entries_identity]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,identitySpin,EuclideanSpace.single]

theorem spin_injective (q : W) (hq : q ≠ 0) : Function.Injective (spin q) := by
  have hn : (‖q‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq))
  intro x y he
  have hm : quaternion q *ᵥ x.ofLp = quaternion q *ᵥ y.ofLp :=
    (realize_apply (quaternion q) x).symm.trans
      ((congrArg WithLp.ofLp he).trans (realize_apply (quaternion q) y))
  have hu := congrArg (fun v => (quaternion q)ᵀ *ᵥ v) hm
  simp only [Matrix.mulVec_mulVec,quaternion_gram,Matrix.smul_mulVec,Matrix.one_mulVec] at hu
  have hxy := smul_right_injective (Fin 3 → ℝ) hn hu
  exact congrArg (WithLp.toLp 2) hxy

end SphereQ
