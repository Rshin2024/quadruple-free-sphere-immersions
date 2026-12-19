import PulseMatch

/-!
# The isolated hit of the canonical quaternion loop

The half-turn product hits the negative ray only at its midpoint and
the prescribed axis. At that point the time derivative is radial and
the two spatial derivatives are the quarter-turn of an injective
tangent frame.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open Orthogonalize (wedge)
open scoped ContDiff Manifold RealInnerProductSpace

variable {u x c : S} {p : P} {t : ℝ}

theorem unit_inner (u x : S) : ⟪u.val,x.val⟫ ≤ 1 ∧ (⟪u.val,x.val⟫ = 1 → u = x) := by
  have he := norm_sub_sq_real u.val x.val
  rw [unit_length,unit_length] at he
  refine ⟨by linarith [sq_nonneg ‖u.val-x.val‖],fun h => ?_⟩
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by linarith : ‖u.val-x.val‖^2 = 0))))

theorem atom_neg (ht : t ∈ interval) (hs : re (atom u t x) ≤ 0) (hi : im (atom u t x) = 0) :
    t = 1/2 ∧ x = u := by
  have he := qt_norm (re (atom u t x)) (im (atom u t x))
  rw [quat_eta,qt_atom_unit,hi,inner_zero_left] at he
  have hn : re (atom u t x) = -1 := by nlinarith
  change Real.cos (Real.pi*t)^2 - Real.sin (Real.pi*t)^2 * ⟪u.val,x.val⟫ = -1 at hn
  have htrig := Real.cos_sq_add_sin_sq (Real.pi*t)
  have hmul := mul_le_mul_of_nonneg_left (unit_inner u x).1 (sq_nonneg (Real.sin (Real.pi*t)))
  have hcos : Real.cos (Real.pi*t) = 0 := by nlinarith
  have hsin : Real.sin (Real.pi*t)^2 = 1 := by rw [hcos] at htrig; linarith
  rw [hcos,hsin] at hn
  refine ⟨?_,((unit_inner u x).2 (by linarith)).symm⟩
  have hp := Real.pi_pos
  have hx : Real.pi*t = Real.pi/2 := Real.strictAntiOn_cos.injOn
    ⟨mul_nonneg hp.le ht.1,mul_le_of_le_one_right hp.le ht.2⟩
    ⟨by linarith,by linarith⟩ (hcos.trans Real.cos_pi_div_two.symm)
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem atom_hits (u : S) : hits (atom u) = {((1/2:ℝ),u)} := by
  ext z
  constructor
  · rintro ⟨ht,hs,hi⟩
    obtain ⟨ha,hb⟩ := atom_neg ht hs hi
    exact Prod.ext ha hb
  rintro rfl
  have h : Real.pi * (1/2) = Real.pi/2 := by ring
  simp only [hits,mem_ofPred_eq,atom,h,Real.cos_pi_div_two,Real.sin_pi_div_two,
    Orthogonalize.unit_sphere,Orthogonalize.wedge_self,re_quat,im_quat]
  norm_num [interval]

def spatial (c : S) := unit ∘ param c
def turn (u : S) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := wedge u.val
    map_add' := Orthogonalize.wedge_add_right _
    map_smul' := fun _ _ => Orthogonalize.wedge_smul_right _ _ _ }

theorem spatial_smooth (c : S) : ContDiff ℝ ∞ (spatial c) :=
  (unit_smooth.comp (param_smooth c)).contDiff

theorem spatial_rank (c : S) (p : P) : Injective (fderiv ℝ (spatial c) p) := by
  have h : Injective (fderiv ℝ (coordinates ∘ spatial c) p) :=
    Attachments.param_rank outward_regular c p
  rw [fderiv_comp p coordinates.differentiableAt
    ((spatial_smooth c).differentiable (by simp) p)] at h
  exact fun _ _ he => h (congrArg (fderiv ℝ coordinates _) he)

theorem spatial_tangent (c : S) (p v : P) :
    ⟪(param c p).val, fderiv ℝ (spatial c) p v⟫ = 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  rw [one_smul] at hd
  have hf := ((spatial_smooth c).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  have hz : HasDerivAt (fun t : ℝ => ‖spatial c (p+t • v)‖^2) 0 0 := by
    have he : (fun t : ℝ => ‖spatial c (p+t • v)‖^2) = fun _ => 1 :=
      funext fun t => by rw [show ‖spatial c (p+t • v)‖ = 1 from unit_length _,one_pow]
    rw [he]
    exact hasDerivAt_const _ _
  have hh := hf.norm_sq.unique hz
  simp only [comp_apply,zero_smul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

theorem atom_velocity (u c : S) (p : P) (d : Chart) :
    fderiv ℝ (view (atom u) c) (1/2,p) d =
      (-Real.pi*d.1) • (u.val+(param c p).val) +
      turn u (fderiv ℝ (spatial c) p d.2) := by
  have line (a v : ℝ) : HasDerivAt (fun s : ℝ => a+s*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add a
  have ht := (line (1/2) d.1).const_mul Real.pi
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const d.2).const_add p
  rw [one_smul] at h
  have hx := ((spatial_smooth c).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h (by simp)
  have hy := (turn u).hasFDerivAt.comp_hasDerivAt 0 hx
  have hc := ((ht.cos.mul ht.sin).smul (hx.const_add u.val)).add ((ht.sin.pow 2).smul hy)
  have hd := (line (1/2) d.1).prodMk h
  have hf := ((view_smooth (atom_loop u) c).differentiable (by simp) (1/2,p)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hd (by simp)
  have e : Real.pi * (1/2) = Real.pi/2 := by ring
  have heq : view (atom u) c =
      fun z => (Real.cos (Real.pi*z.1)*Real.sin (Real.pi*z.1)) •
        (u.val+spatial c z.2) + Real.sin (Real.pi*z.1)^2 • turn u (spatial c z.2) :=
    funext fun _ => im_quat _ _
  rw [heq] at hf
  have hh := hf.unique hc
  rw [← heq] at hh
  simp only [Pi.mul_apply,Pi.pow_apply,comp_apply,zero_smul,zero_mul,add_zero,e,
    Real.cos_pi_div_two,Real.sin_pi_div_two,one_mul,mul_one,zero_add,mul_zero,
    one_pow,one_smul,neg_mul] at hh
  rw [neg_mul]
  exact hh

theorem atom_rank (he : param c p = u) :
    Injective (fderiv ℝ (view (atom u) c) (1/2,p)) := by
  subst u
  let u := param c p
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  rw [atom_velocity] at hd
  change (-Real.pi*d.1) • (u.val+u.val) + wedge u.val (fderiv ℝ (spatial c) p d.2) = 0 at hd
  have hh := congrArg (fun v => ⟪u.val,v⟫) hd
  simp only [inner_add_right,inner_smul_right,Orthogonalize.left_wedge,
    Orthogonalize.unit_sphere,inner_zero_right] at hh
  have h0 : d.1 = 0 := by
    have h1 : -Real.pi*d.1 = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr Real.pi_pos.ne')
  rw [h0,mul_zero,zero_smul,zero_add] at hd
  have hm := Orthogonalize.wedge_sq u.val (fderiv ℝ (spatial c) p d.2)
  have hv : ⟪u.val,fderiv ℝ (spatial c) p d.2⟫ = 0 := spatial_tangent c p d.2
  rw [hd,hv,Orthogonalize.unit_sphere,inner_zero_left] at hm
  have hz : fderiv ℝ (spatial c) p d.2 = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
  exact Prod.ext h0 (spatial_rank c p (hz.trans (map_zero _).symm))

end SphereQ.Loops.Pulse
