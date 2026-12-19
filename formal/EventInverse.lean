import Seams
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth local inverses centered at the origin

We use germs on open neighbourhoods. In particular the inverse in this file
is smooth at every point sufficiently close to zero, as needed to choose
one chart for the full time interval.
-/

noncomputable section
open Set Filter Metric MarkedDisks
open scoped ContDiff Topology

namespace ChartMovie.Crossing

abbrev World := ℝ × Pt
abbrev Levels := Fin 4 → ℝ

section Inversion
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → E} {h : F → G}

/-- Smooth on some neighbourhood of the origin. -/
def Smooth0 (f : E → F) : Prop := ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ f x

theorem Smooth0.at_zero (hf : Smooth0 f) : ContDiffAt ℝ ∞ f 0 :=
  Eventually.self_of_nhds hf

theorem Smooth0.tends (hf : Smooth0 f) (hz : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [hz] using hf.at_zero.continuousAt.tendsto

theorem Smooth0.comp (hh : Smooth0 h) (hf : Smooth0 f) (hz : f 0 = 0) : Smooth0 (h ∘ f) := by
  filter_upwards [hf, (hf.tends hz).eventually hh] with x hx hy
  exact hy.comp _ hx

structure Inverse0 (f : E → F) (g : F → E) : Prop where
  zero : f 0 = 0
  inv_zero : g 0 = 0
  smooth : Smooth0 f
  inv_smooth : Smooth0 g
  left : ∀ᶠ x in 𝓝 0, g (f x) = x
  right : ∀ᶠ y in 𝓝 0, f (g y) = y

theorem Inverse0.symm (H : Inverse0 f g) : Inverse0 g f :=
  ⟨H.inv_zero, H.zero, H.inv_smooth, H.smooth, H.right, H.left⟩

theorem Inverse0.derivative (H : Inverse0 f g) (v : E) :
    fderiv ℝ g 0 (fderiv ℝ f 0 v) = v := by
  have hc : g ∘ f =ᶠ[𝓝 0] id := H.left
  have hd := hc.fderiv_eq (𝕜 := ℝ)
  have hg : DifferentiableAt ℝ g (f 0) := H.zero.symm ▸
    H.inv_smooth.at_zero.differentiableAt (by simp)
  rw [fderiv_comp _ hg (H.smooth.at_zero.differentiableAt (by simp)), H.zero, fderiv_id] at hd
  exact DFunLike.congr_fun hd v

theorem Inverse0.injective (H : Inverse0 f g) :
    Function.Injective (fderiv ℝ f 0) :=
  Function.LeftInverse.injective H.derivative

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem derivative_equiv {x : E} (hs : ContDiffAt ℝ ∞ f x)
    (hi : Function.Injective (fderiv ℝ f x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x := by
  have hb : Function.Bijective (fderiv ℝ f x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (fderiv ℝ f x).toLinearMap)).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv,
    (hs.differentiableAt (by simp)).hasFDerivAt⟩

theorem smooth_inverse (hz : f 0 = 0) (hs : Smooth0 f)
    (hi : Function.Injective (fderiv ℝ f 0))
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ g : F → E, Inverse0 f g := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨A, ha⟩ := derivative_equiv hs.at_zero hi hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hs.at_zero.toOpenPartialHomeomorph f ha hn
  have he : (e : E → F) = f := rfl
  have h₀ : 0 ∈ e.source := hs.at_zero.mem_toOpenPartialHomeomorph_source ha hn
  have h₁ : 0 ∈ e.target := hz ▸ e.map_source h₀
  have h₂ : e.symm 0 = 0 := by simpa only [he,hz] using e.left_inv h₀
  refine ⟨e.symm, hz, h₂, hs, ?_, e.eventually_left_inverse h₀, e.eventually_right_inverse h₁⟩
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [h₂] using (e.continuousAt_symm h₁).tendsto
  have hi' : ∀ᶠ x in 𝓝 0, Function.Injective (fderiv ℝ f x) :=
    (hs.at_zero.continuousAt_fderiv hn).eventually_mem
      (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  filter_upwards [ht.eventually hs, ht.eventually hi', e.open_target.eventually_mem h₁]
    with y hsy hiy hy
  obtain ⟨B,hb⟩ := derivative_equiv hsy hiy hd
  exact e.contDiffAt_symm hy hb hsy

end Inversion

theorem rank_world : Module.finrank ℝ World = Module.finrank ℝ Levels := by
  simp [World, Pt, FixedFoot.Point, Levels, Module.finrank_prod]

end ChartMovie.Crossing
end

#print axioms ChartMovie.Crossing.smooth_inverse
