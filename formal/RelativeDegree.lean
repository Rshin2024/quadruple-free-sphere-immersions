import EversionLowerDegree
import Additional

/-!
# Compact families of isolated signed zeros

We use the oriented boundary theorem with time as the last coordinate.
The spatial domain may vary with time. Only its zero set has to stay
compact, and the interior of the movie need have no regularity of rank.
-/

noncomputable section
open Set Function Filter Module MarkedLabels
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {E Z P Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def jac (e : Z ≃L[ℝ] E) (f : E → Z) (x : E) : ℝ :=
  (e.toContinuousLinearMap.comp (fderiv ℝ f x)).det

structure Simple (e : Z ≃L[ℝ] E) (U : Set E) (f : E → Z) (s : Finset E) : Prop where
  roots : ∀ x, x ∈ s ↔ x ∈ U ∧ f x = 0
  regular : ∀ x ∈ s, jac e f x ≠ 0

def indexSum (e : Z ≃L[ℝ] E) (f : E → Z) (s : Finset E) :=
  ∑ x ∈ s, sgn (jac e f x)

abbrev time := Icc (0:ℝ) 1

def region (U : Set (E × ℝ)) (t : ℝ) := {x | (x,t) ∈ U}
def slice (f : E × ℝ → Z) (t : ℝ) (x : E) := f (x,t)

def tracer (U : Set (E × ℝ)) (f : E × ℝ → Z) :=
  {x | x ∈ U ∧ f x = 0 ∧ x.2 ∈ time}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem block_det (A : (E × P) →L[ℝ] (E × P)) (B : E →L[ℝ] E) (C : P →L[ℝ] P)
    (h₁ : ∀ x, (A (x,0)).1 = B x) (h₂ : ∀ y, (A (0,y)).2 = C y)
    (h₃ : (∀ y, (A (0,y)).1 = 0) ∨ (∀ x, (A (x,0)).2 = 0)) :
    A.det = B.det * C.det := by
  let b := finBasis ℝ E
  let c := finBasis ℝ P
  let M := LinearMap.toMatrix (b.prod c) (b.prod c) A.toLinearMap
  let N := LinearMap.toMatrix b b B.toLinearMap
  let R := LinearMap.toMatrix c c C.toLinearMap
  have hN (i j) : M (.inl i) (.inl j) = N i j := by
    simp [M,N,LinearMap.toMatrix_apply,Basis.prod_apply,h₁]
  have hR (i j) : M (.inr i) (.inr j) = R i j := by
    simp [M,R,LinearMap.toMatrix_apply,Basis.prod_apply,h₂]
  simp only [ContinuousLinearMap.det]
  rw [← LinearMap.det_toMatrix (b.prod c),← LinearMap.det_toMatrix b,
    ← LinearMap.det_toMatrix c]
  change M.det = N.det * R.det
  rcases h₃ with h|h
  · have he : M = Matrix.fromBlocks N 0 (M.submatrix Sum.inr Sum.inl) R := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · exact hN i j
      · simp [M,LinearMap.toMatrix_apply,Basis.prod_apply,h]
      · rfl
      · exact hR i j
    rw [he,Matrix.det_fromBlocks_zero₁₂]
  · have he : M = Matrix.fromBlocks N (M.submatrix Sum.inl Sum.inr) 0 R := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · exact hN i j
      · rfl
      · simp [M,LinearMap.toMatrix_apply,Basis.prod_apply,h]
      · exact hR i j
    rw [he,Matrix.det_fromBlocks_zero₂₁]

omit [FiniteDimensional ℝ P] in
theorem jac_ne_iff (e : Z ≃L[ℝ] E) (f : E → Z) (x : E) :
    jac e f x ≠ 0 ↔ Injective (fderiv ℝ f x) := by
  rw [jac,ContinuousLinearMap.det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not,LinearMap.ker_eq_bot]
  exact e.injective.of_comp_iff (fderiv ℝ f x)

theorem split_jac (e : Z ≃L[ℝ] E) (d : Q ≃L[ℝ] P) {f : E → Z} {h : E × P → Q}
    {x : E} {y : P} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h (x,y)) :
    jac (e.prodCongr d) (fun p => (f p.1,h p)) (x,y) =
      jac e f x * jac d (fun z => h (x,z)) y := by
  have ha := hf.hasFDerivAt.comp (x,y) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,y)))
  have hb := hh.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have hc : HasFDerivAt (fun p => (f p.1,h p))
      (((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E P)).prod (fderiv ℝ h (x,y)))
      (x,y) := ha.prodMk hh.hasFDerivAt
  unfold jac
  rw [hc.fderiv,show fderiv ℝ (fun z => h (x,z)) y = _ from hb.fderiv]
  refine block_det _ _ _ (fun _ => rfl) (fun _ => rfl) (.inl ?_)
  intro z
  change e (fderiv ℝ f x 0) = 0
  simp

private def ends (i : Bool) (x : E × ℝ) := if i then 1 - x.2 else x.2
private def stamp (i : Bool) : ℝ := if i then 1 else 0
private def sense (i : Bool) : ℝ := if i then -1 else 1

omit [FiniteDimensional ℝ E] in
private theorem ends_smooth (i : Bool) :
    ContDiff ℝ ∞ (ends i : E × ℝ → ℝ) := by
  cases i
  · exact contDiff_snd
  · exact contDiff_const.sub contDiff_snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ Z] [FiniteDimensional ℝ E] in
private theorem cut_time (U : Set (E × ℝ)) (f : E × ℝ → Z) :
    Boundary.cut U f ends = tracer U f := by
  ext x
  simp [Boundary.cut,tracer,ends,time,sub_nonneg]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem ends_eq (i : Bool) (x : E × ℝ) : ends i x = 0 ↔ x.2 = stamp i := by
  cases i
  · exact Iff.rfl
  · exact sub_eq_zero.trans eq_comm

private theorem time_det (e : Z ≃L[ℝ] E) {f : E × ℝ → Z} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x,t)) (i : Bool) :
    Boundary.weight (e.prodCongr (.refl ℝ ℝ)) f (ends i) (x,t) =
      jac e (slice f t) x * sense i := by
  let C := sense i • ContinuousLinearMap.id ℝ ℝ
  have hd : C.det = sense i := by
    change LinearMap.det (sense i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,finrank_self,pow_one,mul_one]
  have ht : fderiv ℝ (ends i) (x,t) = C.comp (ContinuousLinearMap.snd ℝ E ℝ) := by
    have ha := hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t))
    cases i
    · simp only [C,sense,Bool.false_eq_true,↓reduceIte,one_smul,ContinuousLinearMap.id_comp]
      exact ha.fderiv
    · apply (ha.const_sub 1).fderiv.trans
      apply ContinuousLinearMap.ext
      intro z
      change -z.2 = (-1:ℝ)*z.2
      ring
  have hx : fderiv ℝ (slice f t) x =
      (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fderiv
  rw [Boundary.weight,ht,jac,hx,← hd]
  refine block_det _ _ _ (fun _ => rfl) (fun _ => rfl) (.inr ?_)
  exact fun _ => C.map_zero

private theorem cast_sign {x : ℝ} (h : x ≠ 0) : (Boundary.sign x : ℝ) = sgn x := by
  rcases h.lt_or_gt with h|h
  · simp [Boundary.sign,sgn,h,h.not_gt]
  · simp [Boundary.sign,sgn,h,h.not_gt]

private theorem sense_ne (i : Bool) : sense i ≠ 0 := by cases i <;> norm_num [sense]

private theorem side_term {x : ℝ} (i : Bool) : sgn (x * sense i) = sgn x * sense i := by
  cases i <;> simp [sense,sgn_neg]

variable {f : E × ℝ → Z} {U : Set (E × ℝ)} {s : Finset E} {e : Z ≃L[ℝ] E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ Z] [FiniteDimensional ℝ E] in
private theorem face_iff (i : Bool) (x : E × ℝ) :
    x ∈ Boundary.face U f ends i ↔ x ∈ U ∧ f x = 0 ∧ x.2 = stamp i := by
  have ht : stamp i ∈ time := by cases i <;> simp [stamp,time]
  simp only [Boundary.face,cut_time,tracer,mem_inter_iff,mem_ofPred_eq,mem_preimage,
    mem_singleton_iff,ends_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.symm ▸ ht⟩,h.2.2⟩⟩

private theorem face_charge (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Bool)
    (hs : Simple e (region U (stamp i)) (slice f (stamp i)) s) :
    (Boundary.charge (e.prodCongr (.refl ℝ ℝ)) U f ends i : ℝ) =
      indexSum e (slice f (stamp i)) s * sense i := by
  classical
  let p := fun x : E => (x,stamp i)
  have hm (x : E × ℝ) : x ∈ Boundary.face U f ends i ↔ x ∈ s.image p := by
    rw [face_iff,Finset.mem_image]
    constructor
    · rintro ⟨hx,hz,he⟩
      have hp : p x.1 = x := Prod.ext rfl he.symm
      exact ⟨x.1,(hs.roots _).mpr ⟨show p x.1 ∈ U by rwa [hp],
        show f (p x.1) = 0 by rwa [hp]⟩,hp⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨((hs.roots _).mp hx).1,((hs.roots _).mp hx).2,rfl⟩
  rw [Boundary.charge_eq,finsum_eq_sum_of_support_subset _ (s := s.image p)
    (by rw [Boundary.contribution_support]; exact fun x hx => (hm x).mp hx),
    Finset.sum_image (show InjOn p (↑s : Set E) from fun _ _ _ _ he => congrArg Prod.fst he),
    Int.cast_sum,indexSum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hm' := (hm (p x)).mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  have hd : DifferentiableAt ℝ f (x,stamp i) :=
    (hf.contDiffAt (hu.mem_nhds hm'.1.1)).differentiableAt (by simp)
  rw [Boundary.contribution,if_pos hm',show p x = (x,stamp i) from rfl,time_det e hd i,
    cast_sign (mul_ne_zero (hs.regular x hx) (sense_ne i)),side_term]

variable [FiniteDimensional ℝ Z]

theorem conservation (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hc : IsCompact (tracer U f))
    {a b : Finset E} (ha : Simple e (region U 0) (slice f 0) a)
    (hb : Simple e (region U 1) (slice f 1) b) :
    indexSum e (slice f 0) a = indexSum e (slice f 1) b := by
  have he (i : Bool) : Simple e (region U (stamp i)) (slice f (stamp i)) (if i then b else a) := by
    cases i
    · exact ha
    · exact hb
  have hg (i : Bool) : ContDiffOn ℝ ∞ (ends i) U := (ends_smooth i).contDiffOn
  have ht : IsCompact (Boundary.cut U f ends) := by rwa [cut_time]
  have hone (i j : Bool) (x : E × ℝ) (_hx : x ∈ Boundary.cut U f ends)
      (hi : ends i x = 0) (hj : ends j x = 0) : i = j := by
    have h := ((ends_eq i x).mp hi).symm.trans ((ends_eq j x).mp hj)
    cases i <;> cases j <;> norm_num [stamp] at *
  have hreg (i : Bool) (x : E × ℝ) (hx : x ∈ Boundary.cut U f ends) (hi : ends i x = 0) :
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (ends i) x)) := by
    rcases x with ⟨x,t⟩
    obtain rfl : t = stamp i := (ends_eq i (x,t)).mp hi
    have hr := (he i).regular x (((he i).roots _).mpr ⟨hx.1,hx.2.1⟩)
    have hd := (hf.contDiffAt (hu.mem_nhds hx.1)).differentiableAt (by simp)
    have hn := (time_det e hd i).trans_ne (mul_ne_zero hr (sense_ne i))
    rw [Boundary.weight,ContinuousLinearMap.det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,
      not_not,LinearMap.ker_eq_bot] at hn
    exact ((e.prodCongr (.refl ℝ ℝ)).injective.of_comp_iff _).mp hn
  have hs := Boundary.signed_boundary (e.prodCongr (.refl ℝ ℝ)) hu hf hg ht hone hreg
  rw [Fintype.sum_bool] at hs
  have h : (Boundary.charge (e.prodCongr (.refl ℝ ℝ)) U f ends true : ℝ) +
      Boundary.charge (e.prodCongr (.refl ℝ ℝ)) U f ends false = 0 := by exact_mod_cast hs
  rw [face_charge hu hf true (he true),face_charge hu hf false (he false)] at h
  simp only [stamp,sense,↓reduceIte,Bool.false_eq_true,mul_neg,mul_one] at h
  linarith

end SphereQ.Relative
end
