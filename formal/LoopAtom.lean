import LoopPulse
import Mathlib.Tactic.Module

/-!
# Quaternion formulas for the canonical loop
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open Orthogonalize (wedge wedge_sq dot wedge_left wedge_right left_wedge right_wedge)
open SpinData (quaternion)

@[simp] theorem qt_zero (a : ℝ) (u : V) : quat a u 0 = a := rfl
@[simp] theorem qt_one (a : ℝ) (u : V) : quat a u 1 = u 0 := rfl
@[simp] theorem qt_two (a : ℝ) (u : V) : quat a u 2 = u 1 := rfl
@[simp] theorem qt_three (a : ℝ) (u : V) : quat a u 3 = u 2 := rfl

theorem qt_norm (a : ℝ) (u : V) : ‖quat a u‖^2 = a^2 + ⟪u,u⟫ := by
  rw [SpinData.norm_coords,dot]
  simp only [qt_zero,qt_one,qt_two,qt_three]
  ring

theorem qt_eta (x : W) : quat (x 0) (imag x) = x := by ext i;fin_cases i <;>rfl
theorem qt_imag (a : ℝ) (u : V) : imag (quat a u) = u := by ext i;fin_cases i <;>rfl

def qt_linear : ℝ × V →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => quat z.1 z.2
    map_add' := by intro u v;ext i;fin_cases i <;>rfl
    map_smul' := by intro a u;ext i;fin_cases i <;>rfl }

theorem qt_identity : quat 1 0 = identitySpin := by
  ext i; fin_cases i <;> simp [identitySpin]

def productQ (a b : ℝ) (u v : V) :=
  quat (a*b - ⟪u,v⟫) (a • v + b • u + wedge u v)

theorem qt_product_norm (a b : ℝ) (u v : V) :
    ‖productQ a b u v‖^2 = ‖quat a u‖^2 * ‖quat b v‖^2 := by
  rw [productQ,qt_norm,qt_norm,qt_norm]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    wedge_sq,wedge_left,wedge_right,left_wedge,right_wedge]
  rw [real_inner_comm v u]
  ring

def halfSpin (t : ℝ) (x : S) : W :=
  quat (Real.cos (Real.pi*t)) (Real.sin (Real.pi*t) • x.val)

theorem qt_half_unit (t : ℝ) (x : S) : ‖halfSpin t x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [halfSpin,qt_norm,one_pow,inner_smul_right,real_inner_smul_left,
    Orthogonalize.unit_sphere,mul_one,← sq,Real.cos_sq_add_sin_sq]

theorem qt_half_ne (t : ℝ) (x : S) : halfSpin t x ≠ 0 :=
  norm_ne_zero_iff.mp ((qt_half_unit _ _).trans_ne one_ne_zero)

theorem cosine_smooth : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (Real.pi*t)) := by fun_prop
theorem sine_smooth : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (Real.pi*t)) := by fun_prop

theorem qt_half_smooth : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry halfSpin) := by
  have hu : ContMDiff Scene 𝓘(ℝ,V) ∞ (fun z : ℝ × S => Real.sin (Real.pi*z.1) • z.2.val) :=
    (sine_smooth.contMDiff.comp contMDiff_fst).smul (unit_smooth.comp contMDiff_snd)
  exact qt_linear.contMDiff.comp ((cosine_smooth.contMDiff.comp contMDiff_fst).prodMk_space hu)

theorem qt_product_atom (u : S) (t : ℝ) (x : S) :
    atom u t x = productQ (Real.cos (Real.pi*t)) (Real.cos (Real.pi*t))
      (Real.sin (Real.pi*t) • u.val) (Real.sin (Real.pi*t) • x.val) := by
  unfold atom productQ
  simp only [inner_smul_right,real_inner_smul_left,Orthogonalize.wedge_smul_left,
    Orthogonalize.wedge_smul_right]
  congr 1
  · ring
  · module

theorem qt_atom_unit (u : S) (t : ℝ) (x : S) : ‖atom u t x‖ = 1 := by
  have h := qt_half_unit t u
  have k := qt_half_unit t x
  unfold halfSpin at h k
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [qt_product_atom,qt_product_norm,h,k,one_pow,mul_one]

theorem qt_wedge (a : V) : ContDiff ℝ ∞ (wedge a) := by
  let T : V →L[ℝ] V := LinearMap.toContinuousLinearMap {
    toFun := wedge a
    map_add' := Orthogonalize.wedge_add_right a
    map_smul' := fun c v => Orthogonalize.wedge_smul_right c a v }
  exact T.contDiff

theorem atom_loop (u : S) : QuaternionLoop (atom u) := by
  constructor
  · have h : ContDiff ℝ ∞ (fun z : ℝ × V =>
        let a := Real.cos (Real.pi*z.1)
        let b := Real.sin (Real.pi*z.1)
        quat (a^2 - b^2 * ⟪u.val,z.2⟫)
          ((a*b) • (u.val+z.2) + b^2 • wedge u.val z.2)) := by
      have ha := cosine_smooth.comp (contDiff_fst (E:=ℝ) (F:=V))
      have hb := sine_smooth.comp (contDiff_fst (E:=ℝ) (F:=V))
      have hi : ContDiff ℝ ∞ (fun z : ℝ × V => ⟪u.val,z.2⟫) :=
        contDiff_const.inner ℝ contDiff_snd
      exact qt_linear.contDiff.comp
        (((ha.pow 2).sub ((hb.pow 2).mul hi)).prodMk
          (((ha.mul hb).smul (contDiff_const.add contDiff_snd)).add
            ((hb.pow 2).smul ((qt_wedge _).comp contDiff_snd))))
    have hu : ContMDiff Scene 𝓘(ℝ,ℝ × V) ∞ (fun z : ℝ × S => (z.1,z.2.val)) :=
      contMDiff_fst.prodMk_space (unit_smooth.comp contMDiff_snd)
    have h' := h.contMDiff.comp hu
    exact h'
  · exact fun t x => norm_ne_zero_iff.mp ((qt_atom_unit u t x).trans_ne one_ne_zero)
  · intro x; simp [atom,qt_identity]
  · intro x; simp [atom,qt_identity]

end SphereQ.Loops
end
