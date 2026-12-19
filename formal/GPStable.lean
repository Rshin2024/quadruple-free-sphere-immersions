import GPPolynomial

/-!
# Stability of the immersion and the open target condition

The perturbation is jointly smooth in the finite-dimensional coefficients,
time and every stereographic chart. Compactness in the time and source
variables gives one neighbourhood of zero coefficients that works over
the full movie. The original movie is unchanged on both closed tails.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology
namespace SphereQ.GP

variable {F : Movie} {u : U}

theorem feature_patch (x : S) : ContDiff ℝ ∞ (fun p => feature (param x p).val) :=
  (feature_sphere.comp (param_smooth x)).contDiff

theorem vary_continuous (h : Smooth F) :
    Continuous (fun z : (Coeff × ℝ) × S => vary F z.1.1 z.1.2 z.2) :=
  (h.cont.comp (continuous_fst.snd.prodMk continuous_snd)).add
    ((cutoff_smooth.continuous.comp continuous_fst.snd).smul
      (continuous_fst.fst.clm_apply (feature_sphere.continuous.comp continuous_snd)))

theorem vary_joint (h : Smooth F) (x : S) :
    ContDiff ℝ ∞ (fun z : (Coeff × ℝ) × P => vary F z.1.1 z.1.2 (param x z.2)) :=
  ((spatial_smooth h x).comp (contDiff_fst.snd.prodMk contDiff_snd)).add
    ((cutoff_smooth.comp contDiff_fst.snd).smul
      (contDiff_fst.fst.clm_apply ((feature_patch x).comp contDiff_snd)))

theorem spatial_derivative_cont {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : T × P → Y} (hg : ContDiff ℝ ∞ G) :
    Continuous (fun z : T × P => fderiv ℝ (fun p => G (z.1,p)) z.2) := by
  let j := ContinuousLinearMap.inr ℝ T P
  have heq (z : T × P) :
      fderiv ℝ (fun p => G (z.1,p)) z.2 = (fderiv ℝ G z).comp j := by
    have hd : HasFDerivAt (fun p => (z.1,p)) j z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact ((hg.differentiable (by simp) z).hasFDerivAt.comp z.2 hd).fderiv
  simp_rw [heq]
  exact (hg.continuous_fderiv (by simp)).clm_comp continuous_const

def varySurface (h : Smooth F) (z : Coeff × ℝ) : Surface :=
  slices (vary_smooth h z.1) z.2

theorem vary_first (h : Smooth F) : FirstOrder (varySurface h) :=
  ⟨vary_continuous h,fun x => spatial_derivative_cont (vary_joint h x)⟩

theorem vary_regular (h : Regular F) : ∀ᶠ B in 𝓝 (0 : Coeff), Regular (vary F B) := by
  have hr : ∀ᶠ B in 𝓝 (0 : Coeff), ∀ t ∈ Icc (0 : ℝ) 1, Imm (vary F B t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply (vary_first h.1).imm (t := (0,t))
    change Imm (vary F 0 t)
    rw [vary_zero]
    exact h.2 t
  filter_upwards [hr] with B hB
  refine ⟨vary_smooth h.1 B,?_⟩
  intro t
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact hB t (Ioo_subset_Icc_self ht)
  · rw [vary_off _ _ ht]
    exact h.2 t

theorem vary_inside (h : Smooth F) (hu : IsOpen u) (hf : ∀ t x, F t x ∈ u) :
    ∀ᶠ B in 𝓝 (0 : Coeff), ∀ t x, vary F B t x ∈ u := by
  have hr : ∀ᶠ B in 𝓝 (0 : Coeff), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, vary F B t x ∈ u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply uniform_eventual
    intro x
    apply (vary_continuous h).continuousAt.eventually_mem
    change u ∈ 𝓝 (vary F 0 t x)
    rw [vary_zero]
    exact hu.mem_nhds (hf _ _)
  filter_upwards [hr] with B hB
  intro t x
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact hB t (Ioo_subset_Icc_self ht) x
  · rw [vary_off _ _ ht]
    exact hf _ _

end SphereQ.GP
end
#print axioms SphereQ.GP.vary_regular
#print axioms SphereQ.GP.vary_inside
