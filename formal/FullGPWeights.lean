import FullGPData

/-!
# First jets at three source points

Keep the polynomial space of degree five used for quadruples. For a
given one of three points, square the product of the two linear
functions vanishing at the other points. Multiplying by a final
affine function controls the derivative at the chosen point while
leaving both other first jets zero.
-/
noncomputable section
open Set Function Filter Module
open scoped ContDiff Topology RealInnerProductSpace
namespace SphereQ.FullGP
open GP Access

def factor (y z : S) (i : Fin 4) : Features →L[ℝ] ℝ :=
  factors ![separating y,separating z,separating y,separating z,Pi.single i 1]

def scalar (y z : S) (u : V) := weight y u * weight z u

theorem scalar_smooth (y z : S) : ContDiff ℝ ∞ (scalar y z) :=
  (weight_smooth y).mul (weight_smooth z)

theorem factor_value (y z : S) (i : Fin 4) (u : V) :
    factor y z i (feature u) = scalar y z u ^ 2 * homogeneous u i := by
  have hi : (∑ j, (Pi.single i (1:ℝ) : Fin 4 → ℝ) j * homogeneous u j) =
      homogeneous u i := by simp [Pi.single_apply,ite_mul]
  rw [factor,factors_apply,Fin.prod_univ_five]
  change (∑ j, separating y j * homogeneous u j) *
    (∑ j, separating z j * homogeneous u j) *
    (∑ j, separating y j * homogeneous u j) *
    (∑ j, separating z j * homogeneous u j) *
    (∑ j, (Pi.single i (1:ℝ) : Fin 4 → ℝ) j * homogeneous u j) = _
  rw [hi,weight_eq,weight_eq,scalar]
  ring

def mask (x y z : S) : Features →L[ℝ] V :=
  combine fun i => factor y z i.succ - x.val i • factor y z 0

theorem mask_value (x y z : S) (u : V) :
    mask x y z (feature u) = scalar y z u ^ 2 • (u-x.val) := by
  ext i
  rw [mask,combine_apply,sub_apply,smul_apply,smul_eq_mul]
  rw [factor_value,factor_value,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  have h : homogeneous u i.succ = u i := by fin_cases i <;> rfl
  rw [h,show homogeneous u 0 = 1 from rfl]
  ring

theorem mask_derivative (x y z : S) (u v : V) :
    mask x y z (fderiv ℝ feature u v) =
      scalar y z u ^ 2 • v + (2*scalar y z u*fderiv ℝ (scalar y z) u v) • (u-x.val) := by
  have h := (mask x y z).hasFDerivAt.comp u
    (feature_smooth.differentiable (by simp) u).hasFDerivAt
  have hd := (((scalar_smooth y z).differentiable (by simp) u).hasFDerivAt.pow 2).smul
    ((hasFDerivAt_id (𝕜:=ℝ) u).sub_const x.val)
  have he : ⇑(mask x y z) ∘ feature = (fun u => scalar y z u ^ 2) • (fun u => id u - x.val) :=
    funext (mask_value x y z)
  rw [he] at h
  have hs := DFunLike.congr_fun (h.unique hd) v
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,id_eq,smul_eq_mul,
    Nat.reduceSub,pow_one,two_smul] at hs
  rw [two_mul,hs]

theorem choose_others {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) (i : Fin (k+1)) :
    ∃ a b : Fin (k+1), a ≠ i ∧ b ≠ i ∧ ∀ j, j ≠ i → j = a ∨ j = b := by
  let p : Fin k := ⟨0,hk⟩
  let q : Fin k := ⟨k-1,by omega⟩
  refine ⟨i.succAbove p,i.succAbove q,i.succAbove_ne p,i.succAbove_ne q,?_⟩
  intro j hj
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hj
  have hh : r = p ∨ r = q := by
    simp only [Fin.ext_iff,p,q]
    omega
  exact hh.imp (congrArg _) (congrArg _)

theorem isolate {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2)
    {p : Fin (k+1) → S} (hp : Injective p) (i : Fin (k+1)) (T : V →L[ℝ] Y) :
    ∃ B : Coeff, (∀ j, B (feature (p j).val) = 0) ∧
      (∀ v, B (fderiv ℝ feature (p i).val v) = T v) ∧
      ∀ j, j ≠ i → ∀ v, B (fderiv ℝ feature (p j).val v) = 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := choose_others hk hk' i
  let r := scalar (p a) (p b) (p i).val ^ 2
  have hr : r ≠ 0 := pow_ne_zero _ (mul_ne_zero
    (mt (weight_zero _ _).mp (hp.ne ha.symm)) (mt (weight_zero _ _).mp (hp.ne hb.symm)))
  have hz (j) (hj : j ≠ i) : scalar (p a) (p b) (p j).val = 0 := by
    rcases h j hj with rfl|rfl <;> simp [scalar,weight_zero]
  refine ⟨r⁻¹ • T.comp (mask (p i) (p a) (p b)),?_,?_,?_⟩
  · intro j
    by_cases he : j = i
    · simp [mask_value,he]
    · simp [mask_value,hz j he]
  · intro v
    rw [smul_apply,ContinuousLinearMap.comp_apply,mask_derivative,sub_self,smul_zero,
      add_zero,map_smul]
    exact inv_smul_smul₀ hr _
  · intro j hj v
    simp [mask_derivative,hz j hj]

theorem spatial_jets {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2)
    {c : Fin (k+1) → S} {q : Fin (k+1) → P} (hi : Injective (fun i => param (c i) (q i)))
    (T : Fin (k+1) → P →L[ℝ] Y) :
    ∃ B : Coeff, (∀ i, B (values (c i) (q i)) = 0) ∧
      ∀ i v, B (fderiv ℝ (values (c i)) (q i) v) = T i v := by
  have h (i) : ∃ B : Coeff, (∀ j, B (values (c j) (q j)) = 0) ∧
      (∀ v, B (fderiv ℝ (values (c i)) (q i) v) = T i v) ∧
      ∀ j, j ≠ i → ∀ v, B (fderiv ℝ (values (c j)) (q j) v) = 0 := by
    obtain ⟨J,hJ⟩ := (fderiv ℝ (raw (c i)) (q i)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (raw_rank (c i) (q i)))
    obtain ⟨B,hb,hb',hb''⟩ := isolate hk hk' hi i ((T i).comp J.toContinuousLinearMap)
    refine ⟨B,hb,?_,?_⟩
    · intro v
      change jet B (c i) (q i) v = _
      rw [jet_eval]
      exact (hb' _).trans (congrArg (T i) (DFunLike.congr_fun hJ v))
    · intro j hj v
      change jet B (c j) (q j) v = _
      rw [jet_eval]
      exact hb'' j hj _
  choose B hb hd he using h
  refine ⟨∑ i, B i,?_,?_⟩
  · intro i
    rw [sum_apply]
    simp [hb]
  · intro i v
    rw [sum_apply,Finset.sum_eq_single i]
    · exact hd i v
    · exact fun j _ hj => he j i hj.symm v
    · simp

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.spatial_jets
