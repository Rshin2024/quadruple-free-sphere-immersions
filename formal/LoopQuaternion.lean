import LoopAtom
import RoomLinear

/-!
# Quaternion action on sphere tangent maps

Multiplication of quaternions composes the polynomial actions.
A half-period along the moving axis reverses the tangent action.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open Orthogonalize (wedge dot wedge_smul_left)
open SpinData (quaternion)

theorem qt_action (a : ℝ) (u w : V) :
    spin (quat a u) w = (a^2-⟪u,u⟫) • w + (2*⟪u,w⟫) • u + (2*a) • wedge u w := by
  have h {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  apply h <;> rw [spin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>
    simp only [dot,wedge,Orthogonalize.triple_zero,Orthogonalize.triple_one,
      Orthogonalize.triple_two,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    simp [quaternion] <;> ring

theorem qt_axial (a b : ℝ) (x : S) (w : V) (hw : ⟪w,x.val⟫ = 0) :
    spin (quat a (b • x.val)) w = (a^2-b^2) • w + (2*a*b) • wedge x.val w := by
  rw [qt_action,real_inner_smul_left,inner_smul_right,Orthogonalize.unit_sphere,
    real_inner_smul_left,real_inner_comm w x.val,hw,wedge_smul_left]
  simp only [mul_zero,zero_mul,zero_smul,add_zero,mul_one,smul_smul,sq]

theorem qt_half_turn (t : ℝ) (x : S) (w : V) (hw : ⟪w,x.val⟫ = 0) :
    spin (halfSpin (t+1/2) x) w = -spin (halfSpin t x) w := by
  rw [halfSpin,halfSpin,show Real.pi*(t+1/2) = Real.pi*t + Real.pi/2 by ring,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,qt_axial _ _ x w hw,qt_axial _ _ x w hw]
  module

theorem qt_half_start (x : S) : halfSpin 0 x = identitySpin := by
  simp [halfSpin,qt_identity]

theorem qt_half_end (x : S) : halfSpin 1 x = -identitySpin := by
  ext i
  fin_cases i <;> simp [halfSpin,identitySpin]

theorem qt_half_mid (x : S) (w : V) (hw : ⟪w,x.val⟫ = 0) :
    spin (halfSpin (1/2) x) w = -w := by
  simpa [qt_half_start,spin_identity] using qt_half_turn 0 x w hw

theorem qt_spin_prod (a b : ℝ) (u v : V) :
    spin (productQ a b u v) = (spin (quat a u)).comp (spin (quat b v)) := by
  have hc (X Y : Mat) : SpinData.entries (X.comp Y) = SpinData.entries X * SpinData.entries Y :=
    LinearMap.toMatrix_comp _ _ _ _ _
  apply SpinData.entries_injective 3
  rw [hc,spin_entries,spin_entries,spin_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,quaternion,
    productQ,dot,wedge] <;> ring

theorem qt_atom_action (u : S) (t : ℝ) (x : S) :
    spin (atom u t x) = (spin (halfSpin t u)).comp (spin (halfSpin t x)) := by
  rw [qt_product_atom,qt_spin_prod];rfl

end SphereQ.Loops
end
