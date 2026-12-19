import EversionLowerAffine

/-!
# Persistence of a simple boundary point

The local parameter implicit function theorem is obtained by appending
the perturbation parameter as an unchanged coordinate. A simple root
persists uniquely in a chosen neighbourhood with any prescribed local
open conditions.
-/

noncomputable section
open Set Function Filter Module
open ChartMovie.Crossing (derivative_equiv)
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem simple_persists {G : E × D → Z} {x : E} (hd : finrank ℝ E = finrank ℝ Z)
    (hs : ContDiffAt ℝ ∞ G (x,0)) (hz : G (x,0) = 0)
    (hi : Injective (fderiv ℝ (fun y => G (y,0)) x))
    {P : E × D → Prop} (hP : ∀ᶠ w in 𝓝 (x,(0 : D)), P w) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ d in 𝓝 (0 : D), (∀ y ∈ O, P (y,d)) ∧ ∃! y, y ∈ O ∧ G (y,d) = 0 := by
  let := FiniteDimensional.complete ℝ (E × D)
  let H := fun z : E × D => (G z,z.2)
  have hH : ContDiffAt ℝ ∞ H (x,0) := hs.prodMk contDiffAt_snd
  have hG := (hs.differentiableAt (by simp)).hasFDerivAt
  have hj : HasFDerivAt (fun y : E => (y,(0 : D))) (ContinuousLinearMap.inl ℝ E D) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _)
  have hJ : fderiv ℝ (fun y => G (y,0)) x =
      (fderiv ℝ G (x,0)).comp (ContinuousLinearMap.inl ℝ E D) := (hG.comp x hj).fderiv
  have hinj : Injective (fderiv ℝ H (x,0)) := by
    unfold H
    rw [(hG.prodMk hasFDerivAt_snd).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨y,d⟩ he
    change (fderiv ℝ G (x,0) (y,d),d) = (0,0) at he
    obtain ⟨hy,rfl⟩ := Prod.mk.inj he
    rw [hJ] at hi
    exact Prod.ext ((injective_iff_map_eq_zero _).mp hi y hy) rfl
  have hdim : finrank ℝ (E × D) = finrank ℝ (Z × D) := by
    rw [finrank_prod,finrank_prod,hd]
  obtain ⟨A,ha⟩ := derivative_equiv hH hinj hdim
  let T := hH.toOpenPartialHomeomorph H ha (by simp)
  have hsrc : (x,0) ∈ T.source := hH.mem_toOpenPartialHomeomorph_source ha (by simp)
  have hx : T (x,0) = 0 := Prod.ext hz rfl
  have htar : 0 ∈ T.target := hx ▸ T.map_source hsrc
  have hx' : T.symm 0 = (x,0) := hx ▸ T.left_inv hsrc
  obtain ⟨O,V,ho,hom,hv,hvm,hsub⟩ := mem_nhds_prod_iff'.mp
    ((T.open_source.eventually_mem hsrc).and hP)
  let v := fun d : D => T.symm (0,d)
  have ht : Tendsto v (𝓝 0) (𝓝 (x,0)) := by
    have h : Tendsto (fun d : D => ((0 : Z),d)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have hc := (T.continuousAt_symm htar).tendsto.comp h
    rw [hx'] at hc
    exact hc
  have htarget : ∀ᶠ d in 𝓝 (0 : D), ((0 : Z),d) ∈ T.target :=
    ((continuous_const.prodMk continuous_id).tendsto _).eventually
      (T.open_target.eventually_mem htar)
  refine ⟨O,ho,hom,?_⟩
  filter_upwards [hv.eventually_mem hvm,ht.fst_nhds.eventually (ho.eventually_mem hom),
    htarget] with d hd' hO hmem
  have he : (G (v d),(v d).2) = (0,d) := T.right_inv hmem
  have h₁ : T ((v d).1,d) = (0,d) := by
    have hh : ((v d).1,d) = v d := Prod.ext rfl (Prod.mk.inj he).2.symm
    exact (congrArg T hh).trans (T.right_inv hmem)
  refine ⟨fun y hy => (hsub (show (y,d) ∈ O ×ˢ V from ⟨hy,hd'⟩)).2,
    (v d).1,⟨hO,congrArg Prod.fst h₁⟩,?_⟩
  rintro y ⟨hy,hg⟩
  have he' : T (y,d) = (0,d) := Prod.ext hg rfl
  have heq : (y,d) = ((v d).1,d) :=
    T.injOn (hsub (show (y,d) ∈ O ×ˢ V from ⟨hy,hd'⟩)).1
      (hsub (show ((v d).1,d) ∈ O ×ˢ V from ⟨hO,hd'⟩)).1 (he'.trans h₁.symm)
  exact (Prod.mk.inj heq).1


variable {U : Set E} {f : E → Z} {h : E → ℝ} {x : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem perturbed_weight (e : (Z × ℝ) ≃L[ℝ] E) (ho : U ∈ 𝓝 x) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffAt ℝ ∞ h x) :
    ContinuousAt (fun w : E × Offset E Z => weight e (perturb f w.2) h w.1) (x,0) := by
  let d := fun w : E × Offset E Z => (fderiv ℝ f w.1 + w.2.1,fderiv ℝ h w.1)
  have hc : ContinuousAt d (x,0) :=
    ((((hf.contDiffAt ho).continuousAt_fderiv (by simp)).comp (f := Prod.fst)
      continuousAt_fst).add continuousAt_snd.fst).prodMk
      ((hh.continuousAt_fderiv (by simp)).comp (f := Prod.fst) continuousAt_fst)
  apply ((gauge_continuous e).continuousAt.comp hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_mem ho] with w hw
  rw [weight,perturb_deriv ((hf.contDiffAt (hu.mem_nhds hw)).differentiableAt (by simp))]
  rfl

omit [FiniteDimensional ℝ Z] in
theorem persistent_sign (e : (Z × ℝ) ≃L[ℝ] E) (ho : U ∈ 𝓝 x) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffAt ℝ ∞ h x)
    (hi : Injective ((fderiv ℝ f x).prod (fderiv ℝ h x))) :
    ∀ᶠ w : E × Offset E Z in 𝓝 (x,0),
      Injective ((fderiv ℝ (perturb f w.2) w.1).prod (fderiv ℝ h w.1)) ∧
      sign (weight e (perturb f w.2) h w.1) = sign (weight e f h x) := by
  let J := fun w : E × Offset E Z => weight e (perturb f w.2) h w.1
  have hj : ContinuousAt J (x,0) := perturbed_weight e ho hu hf hh
  have hn : weight e f h x ≠ 0 := (gauge_ne e).mpr hi
  have h₀ : J (x,0) = weight e f h x := by simp [J]
  have he : ∀ᶠ w in 𝓝 (x,(0 : Offset E Z)), J w ≠ 0 ∧ sign (J w) = sign (weight e f h x) := by
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · filter_upwards [hj.tendsto.eventually (gt_mem_nhds (h₀.trans_lt hneg))] with w hw
      exact ⟨hw.ne,by simp [sign,hw.not_gt,hneg.not_gt]⟩
    · filter_upwards [hj.tendsto.eventually (lt_mem_nhds (hpos.trans_eq h₀.symm))] with w hw
      exact ⟨hw.ne',by simp [sign,hw,hpos]⟩
  exact he.mono fun _ hw => ⟨(gauge_ne e).mp hw.1,hw.2⟩

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.simple_persists
