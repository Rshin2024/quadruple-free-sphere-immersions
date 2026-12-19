import EversionLowerSquare

/-!
# Arbitrary first variations of the incidence residual and heights

The radial velocities set the four norm equations. Interpolating the
two arrays of coefficients then sets all twelve position coordinates
and all four heights without changing the norm equations.
-/
noncomputable section
open Set Filter Function Module
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SphereQ.Parity.Variation
open Loops GP

abbrev Heights := Fin 4 → ℝ
abbrev Total := Z × Heights
abbrev X := E × Coefficients

def incidence (H : Sheet) (w : X) : Total :=
  (residual (adjust H w.2) w.1,values (altitude w.2) w.1)

variable {F G : Movie} {H : Sheet} {z : E} {d : Coefficients}

theorem joint (hd : Deformation F G H) (hr : z ∈ region) (d : Coefficients) :
    ContDiffAt ℝ ∞ (incidence H) (z,d) := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun w : X => w.1.2.2.1 i) :=
    (points_smooth i).comp contDiff_fst
  have hs : ContDiffAt ℝ ∞ (fun w : X => residual H w.1) (z,d) :=
    ((smooth_residual hd).contDiffAt (open_region.mem_nhds hr)).comp (z,d)
      (f:=Prod.fst) contDiffAt_fst
  have hmask : ContDiff ℝ ∞ (fun w : X => mask (w.1.1,w.1.2.1)) :=
    mask_smooth.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have h₀ := contDiffAt_pi.mp hs i
    have hr' : ContDiffAt ℝ ∞ (fun w : X => unit (radial (w.1.2.2.1 i))) (z,d) :=
      ((unit_smooth _).comp (z,d) ((radial_at (hr.1 i)).comp (z,d)
        (f:=fun w : X => w.1.2.2.1 i) ((hp i).contMDiff _))).contDiffAt
    have hj : ContDiffAt ℝ ∞ (fun w : X =>
        mask (w.1.1,w.1.2.1) • w.2.1 (feature (unit (radial (w.1.2.2.1 i))))) (z,d) :=
      hmask.contDiffAt.smul (contDiffAt_snd.fst.clm_apply
        (feature_smooth.contDiffAt.comp (z,d) hr'))
    have hu : ContDiffAt ℝ ∞ (fun w : X => H (w.1.1,w.1.2.1)
        (radial (w.1.2.2.1 i)) - w.1.2.2.2) (z,d) := h₀.snd
    have ht := (hu.add contDiffAt_fst.snd.snd.snd).add hj
    simp only [sub_add_cancel] at ht
    exact h₀.fst.prodMk (ht.sub contDiffAt_fst.snd.snd.snd)
  · apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_snd.snd.clm_apply (feature_smooth.comp (hp i))).fst.contDiffAt

def radialVelocity (z : E) (a : Heights) : X :=
  ((0,0,fun i => (a i / 2) • z.2.2.1 i,0),0)

theorem radial_rank (hd : Deformation F G H) (hr : z ∈ region)
    (he : residual (adjust H d) z = 0) (a : Heights) (i : Fin 4) :
    ((fderiv ℝ (incidence H) (z,d) (radialVelocity z a)).1 i).1 = a i := by
  let w := (z,d)
  let u := radialVelocity z a
  let A : Total →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Y).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Z Heights))
  let B : X →L[ℝ] V := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ Points Y).comp ((ContinuousLinearMap.snd ℝ ℝ (Points × Y)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Points × Y)).comp
        (ContinuousLinearMap.fst ℝ E Coefficients))))
  have hs := ((joint hd hr d).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (A.hasFDerivAt.comp w hs).comp_hasDerivAt_of_eq 0
    (Boundary.line_deriv w u) (by simp)
  have h₂ := (B.hasFDerivAt (x:=w)).comp_hasDerivAt_of_eq 0 (Boundary.line_deriv w u) (by simp)
  have h₃ := h₁.unique (h₂.norm_sq.sub_const 1)
  have hn : ‖z.2.2.1 i‖ ^ 2 = 1 := sub_eq_zero.mp (congrArg Prod.fst (congrFun he i))
  rw [Function.comp_apply,zero_smul,add_zero] at h₃
  refine h₃.trans ?_
  change 2 * ⟪z.2.2.1 i, (a i / 2) • z.2.2.1 i⟫ = a i
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

def correction (v : Fin 4 → Y) (a : Heights) : Total := (fun i => (0,v i),a)

theorem adjust_line (z : E) (d b : Coefficients) (t : ℝ) (H : Sheet) :
    incidence H (z,d+t • b) = incidence H (z,d) + t • correction
      (fun i => mask (z.1,z.2.1) • b.1 (feature (unit (nodes z i))))
      (values (altitude b) z) := by
  apply Prod.ext
  · funext i
    apply Prod.ext
    · simp [incidence,residual,correction]
    simp only [incidence,residual,adjust,nodes,unit,correction,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,add_apply,smul_apply,smul_add]
    rw [smul_comm (mask _)]
    abel
  · funext i
    simp [incidence,values,altitude,correction]

theorem adjust_rank (hd : Deformation F G H) (hr : z ∈ region)
    (hs : z.1 ∈ Ioo (0:ℝ) 1) (ht : z.2.1 ∈ Ioo (0:ℝ) 1)
    (he : residual (adjust H d) z = 0) (v : Fin 4 → Y) (a : Heights) :
    ∃ b : Coefficients, fderiv ℝ (incidence H) (z,d) (0,b) = correction v a := by
  obtain ⟨hn,hp⟩ := project hr he
  obtain ⟨B,hB⟩ := interpolation (by decide) hp.1 (fun i => (mask (z.1,z.2.1))⁻¹ • v i)
  obtain ⟨C,hC⟩ := interpolation (by decide) hp.1 (fun i => (a i,0,0))
  let b : Coefficients := (B,C)
  have hv : (fun i => mask (z.1,z.2.1) • b.1 (feature (unit (nodes z i)))) = v :=
    funext fun i => by rw [show b.1 = B from rfl,hB,smul_inv_smul₀ (mask_pos hs ht).ne']
  have ha : values (altitude b) z = a := by
    funext i
    change (C (feature (z.2.2.1 i))).1 = a i
    rw [← hn i,hC]
  have hline (t : ℝ) :
      incidence H (z,d+t • b) = incidence H (z,d) + t • correction v a :=
    by rw [adjust_line,hv,ha]
  have hh := ((joint hd hr d).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) z).prodMk
      (Boundary.line_deriv d b)) (by simp)
  exact ⟨b,hh.unique ((Boundary.line_deriv _ (correction v a)).congr_of_eventuallyEq
    (Eventually.of_forall hline))⟩

theorem onto (hd : Deformation F G H) (hr : z ∈ region)
    (hs : z.1 ∈ Ioo (0:ℝ) 1) (ht : z.2.1 ∈ Ioo (0:ℝ) 1)
    (he : residual (adjust H d) z = 0) :
    Surjective (fderiv ℝ (incidence H) (z,d)) := by
  rintro ⟨r,a⟩
  let u := radialVelocity z (fun i => (r i).1)
  let c := fderiv ℝ (incidence H) (z,d) u
  obtain ⟨b,hb⟩ := adjust_rank hd hr hs ht he (fun i => (r i).2 - (c.1 i).2) (a-c.2)
  refine ⟨u+(0,b),?_⟩
  rw [map_add,hb]
  change c + _ = (r,a)
  apply Prod.ext
  · funext i
    apply Prod.ext
    · exact (add_zero _).trans (radial_rank hd hr he _ i)
    · exact add_sub_cancel _ _
  · exact add_sub_cancel _ _

end SphereQ.Parity.Variation
end
#print axioms SphereQ.Parity.Variation.onto

