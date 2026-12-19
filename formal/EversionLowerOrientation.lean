import EversionLowerData
import GPSard
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Orienting one-dimensional regular level sets

Replacing the last row of the derivative changes its determinant by a
rank-one formula. In local inverse coordinates this identifies the sign
of every boundary determinant with the direction in which its defining
function crosses zero. No global parametrization of a component is used.
-/

noncomputable section
open Set Filter Function Module
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def gauge (e : (Z × ℝ) ≃L[ℝ] E) (A : E →L[ℝ] Z) (l : E →L[ℝ] ℝ) :=
  (e.toContinuousLinearMap.comp (A.prod l)).det

variable {e : (Z × ℝ) ≃L[ℝ] E} {A : E →L[ℝ] Z} {l : E →L[ℝ] ℝ}
  {f : E → Z} {p : ℝ → E} {t : ℝ}

theorem gauge_continuous (e : (Z × ℝ) ≃L[ℝ] E) :
    Continuous (fun z : (E →L[ℝ] Z) × (E →L[ℝ] ℝ) => gauge e z.1 z.2) := by
  have h : Continuous (fun z : (E →L[ℝ] Z) × (E →L[ℝ] ℝ) => z.1.prod z.2) :=
    (ContinuousLinearMap.prodL ℝ).continuous
  exact ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := e.toContinuousLinearMap)).clm_comp h)

theorem weight_continuousAt (e : (Z × ℝ) ≃L[ℝ] E) {x : E} {h : E → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) :
    ContinuousAt (weight e f h) x :=
  (gauge_continuous e).continuousAt.comp (f := fun y => (fderiv ℝ f y,fderiv ℝ h y))
    ((hf.continuousAt_fderiv (by simp)).prodMk (hh.continuousAt_fderiv (by simp)))

/-- The velocity of this local parametrization points in the direction
in which a positive last row increases. -/
structure Curve (e : (Z × ℝ) ≃L[ℝ] E) (f : E → Z) (p : ℝ → E) (t : ℝ) : Prop where
  level : ∀ᶠ s in 𝓝 t, f (p s) = 0
  directed : ∃ (v : E) (c : ℝ), 0 < c ∧ HasDerivAt p v t ∧
    ∀ g : E →L[ℝ] ℝ, gauge e (fderiv ℝ f (p t)) g = c * g v

theorem Curve.continuousAt (h : Curve e f p t) : ContinuousAt p t := by
  obtain ⟨_,_,_,hv,_⟩ := h.directed
  exact hv.continuousAt

theorem Curve.increases (h : Curve e f p t) {g : E → ℝ} (hd : DifferentiableAt ℝ g (p t))
    (hw : 0 < weight e f g (p t)) :
    (∀ᶠ s in 𝓝[<] t, g (p s) < g (p t)) ∧ (∀ᶠ s in 𝓝[>] t, g (p t) < g (p s)) := by
  obtain ⟨v,c,hc,hv,he⟩ := h.directed
  have hpos : 0 < fderiv ℝ g (p t) v :=
    (mul_pos_iff_of_pos_left hc).mp (hw.trans_eq (he _))
  have hs := (hd.hasFDerivAt.comp_hasDerivAt t hv).tendsto_slope.eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [self_mem_nhdsWithin,hs.filter_mono (nhdsLT_le_nhdsNE t)] with s ht h'
    rw [slope_def_field,div_pos_iff] at h'
    exact sub_neg.mp (h'.resolve_left fun h => (sub_neg.mpr ht).not_ge h.2.le).1
  · filter_upwards [self_mem_nhdsWithin,hs.filter_mono (nhdsGT_le_nhdsNE t)] with s ht h'
    rw [slope_def_field,div_pos_iff] at h'
    exact sub_pos.mp (h'.resolve_right fun h => (sub_pos.mpr ht).not_ge h.2.le).1

theorem Curve.decreases (h : Curve e f p t) {g : E → ℝ} (hd : DifferentiableAt ℝ g (p t))
    (hw : weight e f g (p t) < 0) :
    (∀ᶠ s in 𝓝[<] t, g (p t) < g (p s)) ∧ (∀ᶠ s in 𝓝[>] t, g (p s) < g (p t)) := by
  obtain ⟨v,c,hc,hv,he⟩ := h.directed
  have hneg : fderiv ℝ g (p t) v < 0 := by
    by_contra! hn
    exact hw.not_ge ((mul_nonneg hc.le hn).trans_eq (he _).symm)
  have hs := (hd.hasFDerivAt.comp_hasDerivAt t hv).tendsto_slope.eventually (gt_mem_nhds hneg)
  constructor
  · filter_upwards [self_mem_nhdsWithin,hs.filter_mono (nhdsLT_le_nhdsNE t)] with s ht h'
    rw [slope_def_field,div_neg_iff] at h'
    exact sub_pos.mp (h'.resolve_right fun h => (sub_neg.mpr ht).not_ge h.2.le).1
  · filter_upwards [self_mem_nhdsWithin,hs.filter_mono (nhdsGT_le_nhdsNE t)] with s ht h'
    rw [slope_def_field,div_neg_iff] at h'
    exact sub_neg.mp (h'.resolve_left fun h => (sub_pos.mpr ht).not_ge h.2.le).1

variable [FiniteDimensional ℝ E]

theorem gauge_ne (e : (Z × ℝ) ≃L[ℝ] E) :
    gauge e A l ≠ 0 ↔ Injective (A.prod l) := by
  rw [gauge,ContinuousLinearMap.det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_not,LinearMap.ker_eq_bot]
  exact ⟨fun h _ _ hv => h (congrArg e hv),fun h => e.injective.comp h⟩

theorem gauge_replace (e : (Z × ℝ) ≃L[ℝ] E) {v : E}
    (hv : A v = 0) (hl : l v = 1) (g : E →L[ℝ] ℝ) :
    gauge e A g = gauge e A l * g v := by
  let T := LinearMap.transvection (g.toLinearMap-l.toLinearMap) v
  have he : (e.toContinuousLinearMap.comp (A.prod g)).toLinearMap =
      (e.toContinuousLinearMap.comp (A.prod l)).toLinearMap.comp T := by
    apply LinearMap.ext
    intro x
    change e (A x,g x) = e (A (x+(g x-l x) • v),l (x+(g x-l x) • v))
    rw [map_add,map_smul,hv,smul_zero,add_zero,map_add,map_smul,hl,
      smul_eq_mul,mul_one,add_sub_cancel]
  have hT : LinearMap.det T = g v := by
    rw [show T = _ from rfl,LinearMap.transvection.det]
    change 1 + (g v-l v) = _
    rw [hl,add_sub_cancel]
  rw [gauge,gauge,ContinuousLinearMap.det,he,LinearMap.det_comp,hT]


variable [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem equal_dim (e : (Z × ℝ) ≃L[ℝ] E) :
    finrank ℝ E = finrank ℝ (Z × ℝ) := e.toLinearEquiv.finrank_eq.symm

theorem positive_row (e : (Z × ℝ) ≃L[ℝ] E) (ha : Surjective A) :
    ∃ l : E →L[ℝ] ℝ, 0 < gauge e A l := by
  obtain ⟨Q,hQ,hD⟩ := SphereQ.GP.kernel_coordinates A ha
  have hdim := equal_dim e
  rw [finrank_prod] at hdim
  let T := (LinearEquiv.ofFinrankEq A.ker ℝ (by omega : finrank ℝ A.ker = finrank ℝ ℝ))
    |>.toContinuousLinearEquiv
  let l := T.toContinuousLinearMap.comp Q
  have hi : Injective (A.prod l) := by
    intro x y he
    have hh : (A x,T (Q x)) = (A y,T (Q y)) := he
    exact hQ (Prod.ext (T.injective (Prod.mk.inj hh).2) (Prod.mk.inj hh).1)
  rcases lt_or_gt_of_ne ((gauge_ne e).mpr hi) with h|h
  · have hs : Surjective (A.prod l) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (equal_dim e)
        (f := (A.prod l).toLinearMap)).mp hi
    obtain ⟨v,hv⟩ := hs (0,1)
    change (A v,l v) = (0,1) at hv
    refine ⟨-l,?_⟩
    rw [gauge_replace e (Prod.mk.inj hv).1 (Prod.mk.inj hv).2,neg_apply,
      (Prod.mk.inj hv).2,mul_neg_one]
    exact neg_pos.mpr h
  · exact ⟨l,h⟩

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.positive_row
