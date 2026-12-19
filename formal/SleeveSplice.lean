import SleevePort

/-!
# Splicing the straight germ

In room coordinates every convex combination of the two spatial
derivatives is invertible at the origin. Openness and compactness
give one strip on which this remains true. On the axis the two value
functions agree, so derivatives of the cutoff add a zero term.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

variable {Z G : Solid} {Q : ℝ → Full} {β : ContDiffBump (0:Section)}

def blended (Z : Solid) (Q : ℝ → Full) (β : ContDiffBump (0:Section))
    (t : ℝ) (z : Section) : Y :=
  Z t z + β z • (Q t z - Z t z)

theorem blended_smooth (hZ : ContDiff ℝ ∞ (uncurry Z)) (hQ : ContDiff ℝ ∞ Q)
    (β : ContDiffBump (0:Section)) :
    ContDiff ℝ ∞ (uncurry (blended Z Q β)) :=
  hZ.add ((β.contDiff.comp contDiff_snd).smul
    (((hQ.comp contDiff_fst).clm_apply contDiff_snd).sub hZ))

theorem blended_deriv (hZ : ContDiff ℝ ∞ (uncurry Z)) (β : ContDiffBump (0:Section))
    {z : Section} (he : Q t z = Z t z) :
    fderiv ℝ (blended Z Q β t) z = (1-β z) • fderiv ℝ (Z t) z + β z • Q t := by
  have hz := ((slice_smooth hZ t).differentiable (by simp) z).hasFDerivAt
  have hc := (β.contDiffAt (x:=z) (n:=1)).differentiableAt (by simp)
  have hb := hz.add (hc.hasFDerivAt.smul ((Q t).hasFDerivAt.sub hz))
  apply (hb.congr_fderiv _).fderiv
  rw [Pi.sub_apply,he,sub_self,ContinuousLinearMap.smulRight_zero,add_zero]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,sub_apply]
  module

theorem blended_outside (Z : Solid) (Q : ℝ → Full) (β : ContDiffBump (0:Section))
    (t : ℝ) {z : Section} (hz : β.rOut ≤ ‖z‖) : blended Z Q β t z = Z t z := by
  rw [blended,β.zero_of_le_dist (by rwa [dist_zero_right]),zero_smul,add_zero]

theorem blended_inside (Z : Solid) (Q : ℝ → Full) (β : ContDiffBump (0:Section))
    (t : ℝ) {z : Section} (hz : ‖z‖ ≤ β.rIn) : blended Z Q β t z = Q t z := by
  rw [blended,β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz),one_smul,add_sub_cancel]

theorem rank_strip (hZ : ContDiff ℝ ∞ (uncurry Z)) (hQ : PortPath d (initial Z) Q) :
    ∃ δ > (0:ℝ), ∀ q, |q| < δ → ∀ t ∈ I, ∀ s ∈ I,
      Injective ((1-s) • fderiv ℝ (Z t) (q,0) + s • Q t) := by
  let R := fun z : ℝ × ℝ × ℝ =>
    (1-z.2.2) • fderiv ℝ (Z z.2.1) (z.1,0) + z.2.2 • Q z.2.1
  have hu : Continuous (fun z : ℝ × ℝ × ℝ => (z.2.1,z.1,(0:P))) :=
    continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_const)
  have hR : Continuous R :=
    ((continuous_const.sub continuous_snd.snd).smul ((slice_diff hZ).continuous.comp hu)).add
      (continuous_snd.snd.smul (hQ.smooth.continuous.comp continuous_snd.fst))
  have h : ∀ᶠ q in 𝓝 (0:ℝ), ∀ y ∈ I ×ˢ I, Injective (R (q,y)) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    have hin : Injective (R (0,y)) := hQ.rank y.1 hy.1 y.2 hy.2
    exact (hR.continuousAt (x:=(0,y))).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hin)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,hδ,fun q hq t ht s hs => hh (by rwa [Real.dist_eq,sub_zero] : dist q 0 < δ)
    (t,s) ⟨ht,hs⟩⟩

theorem port_match (h : PortPath d (initial (pulled room G)) Q)
    (hb : 0 < b) (ht : t ∈ I) (he : G t = B) (hg : Straight (room t) d b B)
    {z : Section} (hz : ‖z‖ ≤ b) : Q t z = pulled room G t z := by
  obtain ⟨T,hT,hg⟩ := hg
  have h0 : initial (pulled room G) t = T.toContinuousLinearMap := by
    change fderiv ℝ ((room t).toLocal ∘ G t) 0 = _
    rw [he]
    exact straight_initial hb B T (room t) hg
  rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
  rw [h.fixed t ht T hT h0,h0,pulled,he,hg z hz.1 hz.2,(room t).left]
  rfl

theorem splice_rank (h : Input A H B₀ B₁ room d b c)
    (hg : Filling A H B₀ B₁ c G) (hQ : PortPath d (initial (pulled room G)) Q)
    (hb : β.rOut ≤ b)
    (hr : ∀ q, |q| ≤ β.rOut → ∀ t ∈ I, ∀ s ∈ I, Injective
      ((1-s) • fderiv ℝ (pulled room G t) (q,0) + s • Q t))
    (ht : t ∈ I) (hq : q ∈ I) :
    Injective (fderiv ℝ (blended (pulled room G) Q β t) (q,0)) := by
  rcases le_or_gt |q| β.rOut with hq'|hq'
  · have he := (hQ.axis ht q).trans (pulled_axis h hg ht hq (hq'.trans hb)).symm
    rw [blended_deriv (pulled_smooth h hg) β he]
    exact hr q hq' t ht _ ⟨β.nonneg,β.le_one⟩
  have h₁ : β.rOut < ‖((q,0):Section)‖ :=
    hq'.trans_le (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _)
  have he : blended (pulled room G) Q β t =ᶠ[𝓝 (q,0)] pulled room G t := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h₁)] with z hz
    exact blended_outside _ _ _ _ hz.le
  rw [he.fderiv_eq]
  exact pulled_rank room hg ht hq

end SphereQ.Sleeves
end
