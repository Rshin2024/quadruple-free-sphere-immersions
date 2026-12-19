import EventNormal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extending the chart to a family of spatial diffeomorphisms

Write the germ as its linear part plus a remainder. Precomposing just
the remainder with a rescaled compactly supported smooth map keeps the
remainder globally small in Lipschitz norm. The inverse function theorem
then gives a global smooth inverse. A linear coordinate preserved by the
germ, here physical time, is preserved exactly by this construction.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace ChartMovie.Crossing

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth map into an arbitrarily small neighbourhood, agreeing with
the identity near zero. Its Lipschitz constant is independent of the
neighbourhood. -/
theorem saturation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ K : ℝ≥0, ∀ s ∈ 𝓝 (0 : E), ∃ β : E → E, ContDiff ℝ ∞ β ∧ LipschitzWith K β ∧
      β =ᶠ[𝓝 0] id ∧ (∀ x, β x ∈ s) ∧ HasCompactSupport β := by
  let b : ContDiffBump (0 : E) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let B : E → E := fun x => b x • x
  have hB : ContDiff ℝ ∞ B := b.contDiff.smul contDiff_id
  have hc : HasCompactSupport B := b.hasCompactSupport.smul_right (f' := (id : E → E))
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hB (by simp)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hB.continuous
  refine ⟨K,fun s hs => ?_⟩
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,hr,hr'⟩ := exists_pos_mul_lt hd C
  let β := fun x : E => r • B (r⁻¹ • x)
  have hdil : ContDiff ℝ ∞ (fun x : E => r⁻¹ • x) := contDiff_const.smul contDiff_id
  refine ⟨β, contDiff_const.smul (hB.comp hdil), ?_, ?_, ?_, ?_⟩
  · apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    unfold β
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hK _ _) hr.le).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact le_of_eq (by field_simp)
  · have ht : Tendsto (fun x : E => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using hdil.continuous.tendsto 0
    filter_upwards [ht.eventually b.eventuallyEq_one] with x hx
    change b (r⁻¹ • x) = 1 at hx
    simp [β,B,hx,smul_inv_smul₀ hr.ne']
  · intro x
    apply hd'
    rw [mem_ball_zero_iff]
    unfold β
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (hC _) hr.le).trans_lt ((mul_comm r C).trans_lt hr')
  · exact (hc.comp_smul (inv_ne_zero hr.ne')).smul_left

variable {f : E → E} {A : E ≃L[ℝ] E} {c : ℝ≥0}

/-- A globally small nonlinear part gives a global diffeomorphism.
The differential of the nonlinear part has the same norm bound. -/
theorem global_inverse (hs : ContDiff ℝ ∞ f)
    (he : ApproximatesLinearOn f (A : E →L[ℝ] E) univ c)
    (hc : c < ‖(A.symm : E →L[ℝ] E)‖₊⁻¹) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  let := FiniteDimensional.complete ℝ E
  have hinj (x : E) : Function.Injective (fderiv ℝ f x) := by
    have hb := ((hs.differentiable (by simp) x).hasFDerivAt.sub
      (A : E →L[ℝ] E).hasFDerivAt).le_of_lipschitz
        (lipschitzOnWith_univ.mp he.lipschitzOnWith)
    have hh : ApproximatesLinearOn (fderiv ℝ f x) (A : E →L[ℝ] E) univ c := by
      intro u _ v _
      rw [← map_sub]
      exact ContinuousLinearMap.le_of_opNorm_le _ hb (u-v)
    exact injOn_univ.mp (hh.injOn (.inr hc))
  let e := he.toHomeomorph f (.inr hc)
  refine ⟨e.symm, ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨B,hb⟩ := derivative_equiv hs.contDiffAt (hinj (e.symm y)) rfl
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y) hb hs.contDiffAt

/-- A global extension of a smooth diffeomorphism germ. The extension
agrees with its central linear part off a compact set, and preserves
all linear coordinates fixed by the original germ. -/
theorem extension [Nontrivial E] (hs : Smooth0 f) (hz : f 0 = 0)
    (ha : HasFDerivAt f (A : E →L[ℝ] E) 0) :
    ∃ F G : E → E, F =ᶠ[𝓝 0] f ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      HasCompactSupport (F - ⇑A) ∧
      ∀ ℓ : E →L[ℝ] ℝ, (∀ x, ℓ (f x) = ℓ x) → ∀ x, ℓ (F x) = ℓ x := by
  obtain ⟨K,hK⟩ := saturation E
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt (inv_pos.mpr A.nnnorm_symm_pos) K
  obtain ⟨s,hs₀,he⟩ := (hs.at_zero.hasStrictFDerivAt' ha (by simp)).approximates_deriv_on_nhds
    (.inr hc)
  obtain ⟨β,hβ,hLip,hid,hmem,hcomp⟩ := hK _ (inter_mem hs₀ hs)
  let F := fun x => A x + (f (β x) - A (β x))
  have hF : ContDiff ℝ ∞ F := by
    have hf : ContDiff ℝ ∞ (f ∘ β) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      have hfx : ContDiffAt ℝ ∞ f (β x) := (hmem x).2
      exact hfx.comp _ hβ.contDiffAt
    exact A.contDiff.add (hf.sub (A.contDiff.comp hβ))
  have hsub : F - ⇑A = (f - ⇑A) ∘ β := by
    ext x
    simp [F]
  have happrox : ApproximatesLinearOn F (A : E →L[ℝ] E) univ (c*K) := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [ContinuousLinearEquiv.coe_coe, hsub]
    exact he.lipschitzOnWith.comp hLip.lipschitzOnWith fun x _ => (hmem x).1
  obtain ⟨G,hG,hl,hr⟩ := global_inverse hF happrox (by rw [mul_comm]; exact hc')
  refine ⟨F,G,?_,hF,hG,hl,hr,?_,?_⟩
  · filter_upwards [hid] with x hx
    simp [F,hx]
  · rw [hsub]
    exact hcomp.comp_left (by simp [hz])
  · intro ℓ hℓ x
    have hderiv := ℓ.hasFDerivAt.comp 0 ha
    have heq : ℓ ∘ f = ⇑ℓ := funext hℓ
    rw [heq] at hderiv
    have hA (v : E) : ℓ (A v) = ℓ v :=
      DFunLike.congr_fun (hderiv.unique ℓ.hasFDerivAt) v
    simp [F,hA,hℓ]

end Extension
end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.extension
