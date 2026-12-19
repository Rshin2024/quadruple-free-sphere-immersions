import EversionLowerSard
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Regularizing the interior without a higher-dimensional Sard theorem

A singular zero has a nonzero Lagrange multiplier. Include it among the
unknowns and set the value and the paired derivative to zero. These
equations form a square system for every pair of dimensions. Every
nonzero multiplier gives a kernel direction by scaling, while arbitrary
affine changes prescribe the value and paired derivative independently.
-/

noncomputable section
open Set Filter Function MeasureTheory Module
open scoped ContDiff Topology
namespace SphereQ.Boundary

abbrev Offset (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := (E →L[ℝ] Z) × Z

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : E → Z} {U : Set E} {x : E}

def perturb (f : E → Z) (d : Offset E Z) (x : E) := f x + d.1 x + d.2

@[simp] theorem perturb_zero (f : E → Z) : perturb f 0 = f := by
  funext x
  simp [perturb]

theorem perturb_deriv (hf : DifferentiableAt ℝ f x) (d : Offset E Z) :
    fderiv ℝ (perturb f d) x = fderiv ℝ f x + d.1 :=
  ((hf.hasFDerivAt.add d.1.hasFDerivAt).add_const d.2).fderiv

theorem perturb_smooth (hs : ContDiffAt ℝ ∞ f x) (d : Offset E Z) :
    ContDiffAt ℝ ∞ (perturb f d) x :=
  (hs.add d.1.contDiff.contDiffAt).add contDiffAt_const

theorem perturb_joint (hs : ContDiffAt ℝ ∞ f x) (d : Offset E Z) :
    ContDiffAt ℝ ∞ (fun z : E × Offset E Z => perturb f z.2 z.1) (x,d) :=
  ((hs.comp (x,d) (f := Prod.fst) contDiffAt_fst).add
    (contDiffAt_snd.fst.clm_apply contDiffAt_fst)).add contDiffAt_snd.snd

theorem perturb_adjust (f : E → Z) (d h : Offset E Z) (t : ℝ) (x : E) :
    perturb f (d+t • h) x = perturb f d x + t • (h.1 x + h.2) := by
  simp only [perturb,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_apply,smul_apply,smul_add]
  abel

def multiplier (f : E → Z) (w : (E × (Z →L[ℝ] ℝ)) × Offset E Z) :
    Z × (E →L[ℝ] ℝ) :=
  (perturb f w.2 w.1.1,w.1.2.comp (fderiv ℝ f w.1.1 + w.2.1))

theorem multiplier_smooth (hs : ContDiffAt ℝ ∞ f x) (l : Z →L[ℝ] ℝ) (d : Offset E Z) :
    ContDiffAt ℝ ∞ (multiplier f) ((x,l),d) := by
  have h₁ : ContDiffAt ℝ ∞ (fun w : (E × (Z →L[ℝ] ℝ)) × Offset E Z =>
      perturb f w.2 w.1.1) ((x,l),d) :=
    (perturb_joint hs d).comp ((x,l),d) (f := fun w => (w.1.1,w.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h₂ : ContDiffAt ℝ ∞ (fun w : (E × (Z →L[ℝ] ℝ)) × Offset E Z =>
      fderiv ℝ f w.1.1) ((x,l),d) :=
    (hs.fderiv_right le_rfl).comp ((x,l),d) (f := fun w => w.1.1) contDiffAt_fst.fst
  exact h₁.prodMk (contDiffAt_fst.snd.clm_comp (h₂.add contDiffAt_snd.fst))

theorem line_deriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a v : A) :
    HasDerivAt (fun t : ℝ => a+t • v) v 0 :=
  (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a).congr_deriv (one_smul _ _)

theorem multiplier_onto (hs : ContDiffAt ℝ ∞ f x) {l : Z →L[ℝ] ℝ} (hl : l ≠ 0)
    (d : Offset E Z) : Surjective (fderiv ℝ (multiplier f) ((x,l),d)) := by
  have hn : ∃ v, l v ≠ 0 := by
    by_contra! hh
    exact hl (ContinuousLinearMap.ext hh)
  obtain ⟨v,hv⟩ := hn
  let w := (l v)⁻¹ • v
  have hw : l w = 1 := by rw [show w = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  rintro ⟨y,k⟩
  let A := k.smulRight w
  let h : Offset E Z := (A,y - A x)
  have hk : l.comp A = k := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,show A u = k u • w from rfl,
      map_smul,hw,smul_eq_mul,mul_one]
  have he (t : ℝ) :
      multiplier f ((x,l),d+t • h) = multiplier f ((x,l),d) + t • (y,k) := by
    have hh : A x + h.2 = y := add_sub_cancel _ _
    simp only [multiplier,perturb_adjust,hh,Prod.fst_add,Prod.smul_fst,Prod.smul_mk,
      Prod.mk_add_mk,← add_assoc,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,
      show h.1 = A from rfl,hk]
  have hd := ((multiplier_smooth hs l d).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) (x,l)).prodMk (line_deriv d h)) (by simp)
  exact ⟨(0,h),hd.unique ((line_deriv _ (y,k)).congr_of_eventuallyEq
    (Eventually.of_forall he))⟩


theorem multiplier_kernel (hs : ContDiffAt ℝ ∞ f x)
    {l : Z →L[ℝ] ℝ} {d : Offset E Z}
    (hl : l.comp (fderiv ℝ f x + d.1) = 0) :
    fderiv ℝ (fun y => multiplier f (y,d)) (x,l) (0,l) = 0 := by
  let F := fun y => multiplier f (y,d)
  have hd : DifferentiableAt ℝ F (x,l) :=
    ((multiplier_smooth hs l d).comp (x,l) (f := fun u => (u,d))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have he (t : ℝ) : F (x,l+t • l) = F (x,l) := by
    simp only [F,multiplier,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,
      hl,smul_zero,add_zero]
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) x).prodMk (line_deriv l l)) (by simp)
  exact hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall he))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem dual_dim (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    finrank ℝ (X →L[ℝ] ℝ) = finrank ℝ X := by
  rw [← (LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (X →L[ℝ] ℝ)).finrank_eq,
    Module.finrank_linearMap ℝ ℝ,finrank_self,mul_one]

omit [FiniteDimensional ℝ E] in
theorem annihilator {T : E →L[ℝ] Z} (hn : ¬Surjective T) :
    ∃ l : Z →L[ℝ] ℝ, l ≠ 0 ∧ l.comp T = 0 := by
  have hne : T.toLinearMap.range ≠ ⊤ := mt LinearMap.range_eq_top.mp hn
  obtain ⟨x,hx⟩ := SetLike.exists_not_mem_of_ne_top _ hne
  obtain ⟨l,hl,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨l.toContinuousLinearMap,?_,?_⟩
  · intro he
    exact hl (DFunLike.congr_fun he x)
  · exact ContinuousLinearMap.ext fun y =>
      (LinearMap.le_ker_iff_map.mpr h) (show T y ∈ T.toLinearMap.range from ⟨y,rfl⟩)

theorem regular_affine (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ f U)
    {P : Offset E Z → Prop} (hp : ∀ᶠ d in 𝓝 0, P d) :
    ∃ d, (∀ x ∈ U, perturb f d x = 0 → Surjective (fderiv ℝ (perturb f d) x)) ∧ P d := by
  let : MeasurableSpace (Offset E Z) := borel _
  let : BorelSpace (Offset E Z) := ⟨rfl⟩
  let V := {w : (E × (Z →L[ℝ] ℝ)) × Offset E Z | w.1.1 ∈ U}
  have hv : IsOpen V := ho.preimage continuous_fst.fst
  have hd : finrank ℝ (E × (Z →L[ℝ] ℝ)) = finrank ℝ (Z × (E →L[ℝ] ℝ)) := by
    rw [finrank_prod,finrank_prod,dual_dim,dual_dim,add_comm]
  have hF : ContDiffOn ℝ ∞ (multiplier f) V := by
    rintro ⟨⟨x,l⟩,d⟩ hx
    exact (multiplier_smooth (hs.contDiffAt (ho.mem_nhds hx)) l d).contDiffWithinAt
  obtain ⟨d,hh,hp'⟩ := exists_near (regular_ae hv hF hd.le) hp
  refine ⟨d,?_,hp'⟩
  intro x hx hz
  have hfx := hs.contDiffAt (ho.mem_nhds hx)
  rw [perturb_deriv (hfx.differentiableAt (by simp))]
  by_contra hn
  obtain ⟨l,hl,he⟩ := annihilator hn
  have hreg := hh (x,l) hx (Prod.ext hz he) (multiplier_onto hfx hl d)
  have hin := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℝ (fun y => multiplier f (y,d)) (x,l)).toLinearMap)).mpr hreg
  have hzero : ((0 : E),l) = 0 :=
    hin ((multiplier_kernel hfx he).trans (map_zero _).symm)
  exact hl (congrArg Prod.snd hzero)

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.regular_affine
