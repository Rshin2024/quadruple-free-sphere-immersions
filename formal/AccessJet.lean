import GPIncidence
import GPTrace

/-!
# Prescribing first jets independently at two points

The polynomial parameter space for quadruple events also controls
first derivatives. Multiplication by (1 − ⟪z,y⟫)² kills a value and
all first derivatives at y. A linear factor vanishing at a distinct
x then prescribes the derivative at x without changing either value.
-/

noncomputable section
open Set Function SphereQ.GP
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ.Access

def weight (y : S) (z : V) := 1 - ⟪z,y.val⟫

theorem weight_eq (y : S) (z : V) :
    (∑ i, separating y i * homogeneous z i) = weight y z := by
  rw [weight,Fin.sum_univ_four,PiLp.inner_apply,Fin.sum_univ_three]
  simp [separating,homogeneous]
  ring

theorem weight_smooth (y : S) : ContDiff ℝ ∞ (weight y) :=
  contDiff_const.sub (contDiff_id.inner ℝ contDiff_const)

theorem weight_zero (x y : S) : weight y x.val = 0 ↔ x = y := by
  rw [← weight_eq]
  exact separating_zero x y

def term (y : S) (i : Fin 4) : Features →L[ℝ] ℝ :=
  factors ![separating y,separating y,GP.constant,GP.constant,Pi.single i 1]

theorem term_eval (y : S) (i : Fin 4) (z : V) :
    term y i (feature z) = weight y z ^ 2 * homogeneous z i := by
  have hc : (∑ j, GP.constant j * homogeneous z j) = 1 := by
    simp [Fin.sum_univ_four,GP.constant,homogeneous]
  have hi : (∑ j, (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j * homogeneous z j) =
      homogeneous z i := by
    simp [Pi.single_apply,ite_mul]
  rw [term,factors_apply,Fin.prod_univ_five]
  change (∑ j, separating y j * homogeneous z j) *
    (∑ j, separating y j * homogeneous z j) *
    (∑ j, GP.constant j * homogeneous z j) * (∑ j, GP.constant j * homogeneous z j) *
    (∑ j, (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j * homogeneous z j) = _
  rw [hc,hi,weight_eq,mul_one,mul_one,sq]

def combine (F : Fin 3 → Features →L[ℝ] ℝ) : Features →L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi F)

theorem combine_apply (F : Fin 3 → Features →L[ℝ] ℝ) (u : Features) (i : Fin 3) :
    combine F u i = F i u := rfl

def mask (x y : S) : Features →L[ℝ] V :=
  combine fun i => term y i.succ - x.val i • term y 0

theorem mask_eval (x y : S) (z : V) :
    mask x y (feature z) = weight y z ^ 2 • (z-x.val) := by
  ext i
  rw [mask,combine_apply,sub_apply,smul_apply,smul_eq_mul]
  rw [term_eval,term_eval,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  have h : homogeneous z i.succ = z i := by fin_cases i <;> rfl
  rw [h,show homogeneous z 0 = 1 from rfl]
  ring

theorem mask_derivative (x y : S) (z v : V) :
    mask x y (fderiv ℝ feature z v) =
      weight y z ^ 2 • v + (2*weight y z*fderiv ℝ (weight y) z v) • (z-x.val) := by
  have h := (mask x y).hasFDerivAt.comp z (feature_smooth.differentiable (by simp) z).hasFDerivAt
  have hd := (((weight_smooth y).differentiable (by simp) z).hasFDerivAt.pow 2).smul
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x.val)
  have he : ⇑(mask x y) ∘ feature = (fun z => weight y z ^ 2) • (fun z => id z - x.val) :=
    funext (mask_eval x y)
  rw [he] at h
  have hs := DFunLike.congr_fun (h.unique hd) v
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,id_eq,smul_eq_mul,
    Nat.reduceSub,pow_one,two_smul] at hs
  rw [two_mul,hs]

theorem isolate {x y : S} (h : x ≠ y) (T : V →L[ℝ] Y) :
    ∃ B : Coeff, B (feature x.val) = 0 ∧ B (feature y.val) = 0 ∧
      (∀ v, B (fderiv ℝ feature x.val v) = T v) ∧
      ∀ v, B (fderiv ℝ feature y.val v) = 0 := by
  let r := weight y x.val ^ 2
  have hn : r ≠ 0 := pow_ne_zero _ (mt (weight_zero x y).mp h)
  have hz := (weight_zero y y).mpr rfl
  refine ⟨r⁻¹ • T.comp (mask x y),?_,?_,?_,?_⟩
  · simp [mask_eval]
  · simp [mask_eval,hz]
  · intro v
    rw [smul_apply,ContinuousLinearMap.comp_apply,mask_derivative,sub_self,smul_zero,
      add_zero,map_smul]
    exact inv_smul_smul₀ hn _
  · intro v
    simp [mask_derivative,hz]

def raw (c : S) (p : P) := (param c p).val

theorem raw_smooth (c : S) : ContDiff ℝ ∞ (raw c) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ (Subtype.val : S → V) := contMDiff_coe_sphere
  exact (hs.comp (param_smooth c)).contDiff

theorem raw_rank (c : S) (p : P) : Injective (fderiv ℝ (raw c) p) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ (Subtype.val : S → V) := contMDiff_coe_sphere
  have hc : (chartAt P c).MDifferentiable (𝓡 2) (𝓡 2) := mdifferentiable_chart c
  have hp : p ∈ (chartAt P c).symm.source := by
    rw [OpenPartialHomeomorph.symm_source,param_target]
    exact mem_univ _
  change Injective (fderiv ℝ (Subtype.val ∘ param c) p)
  rw [← mfderiv_eq_fderiv,mfderiv_comp _ ((hs _).mdifferentiableAt (by simp))
    ((param_smooth c p).mdifferentiableAt (by simp))]
  exact (injective_mvfderiv_subtypeVal_sphere _).comp (hc.symm.mfderiv_injective hp)

def values (c : S) := feature ∘ raw c
def jet (B : Coeff) (c : S) (p : P) := B.comp (fderiv ℝ (values c) p)

theorem jet_eval (B : Coeff) (c : S) (p v : P) :
    jet B c p v = B (fderiv ℝ feature (raw c p) (fderiv ℝ (raw c) p v)) := by
  rw [jet,values,fderiv_comp _ (feature_smooth.differentiable (by simp) _)
    ((raw_smooth c).differentiable (by simp) _)]
  rfl

variable {c d : S} {p q : P}

theorem one_jet (h : param c p ≠ param d q) (T : P →L[ℝ] Y) :
    ∃ B : Coeff, B (values c p) = 0 ∧ B (values d q) = 0 ∧
      jet B c p = T ∧ jet B d q = 0 := by
  obtain ⟨J,hJ⟩ := (fderiv ℝ (raw c) p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (raw_rank c p))
  obtain ⟨B,hx,hy,hx',hy'⟩ := isolate h (T.comp J.toContinuousLinearMap)
  refine ⟨B,hx,hy,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [jet_eval]
    apply (hx' _).trans
    exact congrArg T (DFunLike.congr_fun hJ v)
  · apply ContinuousLinearMap.ext
    intro v
    rw [jet_eval]
    exact hy' _

theorem two_jets (h : param c p ≠ param d q) (x y : Y) (U V : P →L[ℝ] Y) :
    ∃ B : Coeff, B (values c p) = x ∧ B (values d q) = y ∧
      jet B c p = U ∧ jet B d q = V := by
  have hi : Injective (![param c p,param d q] : Fin 2 → S) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,h.symm]
  obtain ⟨B,hB⟩ := interpolation (by decide) hi ![x,y]
  have h₀ : B (values c p) = x := hB 0
  have h₁ : B (values d q) = y := hB 1
  obtain ⟨D,hd,he,hu,hv⟩ := one_jet h (U - jet B c p)
  obtain ⟨D',hd',he',hu',hv'⟩ := one_jet h.symm (V - jet B d q)
  have add (R T : Coeff) (a : S) (z : P) :
      jet (R+T) a z = jet R a z + jet T a z := ContinuousLinearMap.add_comp _ _ _
  refine ⟨B+D+D',by simp [hd,he',h₀],by simp [he,hd',h₁],?_,?_⟩
  · simp [add,hu,hv']
  · simp [add,hv,hu']

end SphereQ.Access
end
#print axioms SphereQ.Access.two_jets
