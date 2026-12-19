import OrientationLaw
import LayoutClass
import SleeveRank

/-! # The foot sign and its invariance under recutting -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open TestSpheres (det orientation)
open Mount (e₁ e₂)
open Tubes (Section J Width)
open Sleeves (columns)

variable {u : U} {f : Map} {K : Kit} {e : Width}

theorem axis_differential {B : Section → Y} (h : ContDiff ℝ ∞ B) (q : ℝ) :
    deriv (fun s => B (s,0)) q = fderiv ℝ B (q,0) (1,0) := by
  have hq : HasDerivAt (fun s : ℝ => (s,(0:P))) (1,0) q :=
    (hasDerivAt_id' q).prodMk (hasDerivAt_const q _)
  exact (((h.differentiable (by simp) (q,0)).hasFDerivAt).comp_hasDerivAt_of_eq q hq rfl).deriv

theorem Valid.frame (h : Valid u f K) (i : J) :
    fderiv ℝ (K.tube i) (K.stop i,0) =
    columns (K.velocity i) (fderiv ℝ (f ∘ K.foot i) 0) := by
  have he : (fun p => K.tube i (K.stop i,p)) =ᶠ[𝓝 0] f ∘ K.foot i := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds
      (by simpa using h.rim_pos i : ‖(0:P)‖ < K.rim i))] with p hp
    exact h.base i p hp.le
  apply ContinuousLinearMap.ext
  rintro ⟨s,p⟩
  rw [Sleeves.columns_apply,Kit.velocity,axis_differential (h.smooth i),← he.fderiv_eq]
  change _ = _ + Sleeves.plane (K.tube i) (K.stop i) p
  rw [Sleeves.plane_at (h.smooth i),← map_smul,← map_add]
  simp

theorem Valid.full (h : Valid u f K) (i : J) :
    Injective (columns (K.velocity i) (fderiv ℝ (f ∘ K.foot i) 0)) := by
  rw [← h.frame i]
  exact h.rank _ _ (right_mem_Icc.mpr (h.stop_pos i).le)

theorem Valid.pressure_ne (h : Valid u f K) (i : J) :
    pressure f (K.foot i) 0 (K.velocity i) ≠ 0 := nonzero_of_rank (h.full i)

theorem Valid.truth (h : Valid u f K) (hf : Imm f) (i : J) :
    Signed f K i (Kit.bits f K i) := by
  have hn := mul_ne_zero (h.pressure_ne i) (h.polar_ne hf i)
  unfold Signed Kit.bits
  by_cases h' : 0 < pressure f (K.foot i) 0 (K.velocity i) * polar (K.foot i) 0
  · simp [h',orientation]
  have hl := lt_of_le_of_ne (le_of_not_gt h') hn
  simpa [h',orientation] using hl

theorem recut_velocity (h : Valid u f K) (he : Shorter K.stop e) (i : J) :
    (K.recut e).velocity i = K.velocity i := by
  have hp := (he i).1
  have hq : ∀ᶠ q in 𝓝 (e i), 2*e i/3 < q := lt_mem_nhds (by linarith)
  have hh : (fun q => (K.recut e).tube i (q,0)) =ᶠ[𝓝 (e i)]
      (fun q => K.tube i (q+(K.stop i-e i),0)) := by
    filter_upwards [hq] with q hq'
    have h1 : 1 ≤ (q-e i/3)/(2*e i/3-e i/3) :=
      (one_le_div (by linarith)).mpr (by linarith)
    simp [Kit.recut,lift,speedup,MarkedRound.step,Real.smoothTransition.one_of_one_le h1]
  have h1 : HasDerivAt (fun q => (q+(K.stop i-e i),(0:P))) (1,0) (e i) :=
    ((hasDerivAt_id' (e i)).add_const _).prodMk (hasDerivAt_const _ _)
  have hd := (((h.smooth i).differentiable (by simp) (K.stop i,0)).hasFDerivAt
    ).comp_hasDerivAt_of_eq (e i) h1 (by simp)
  change deriv (fun q => (K.recut e).tube i (q,0)) (e i) = _
  rw [hh.deriv_eq,Kit.velocity,axis_differential (h.smooth i)]
  exact hd.deriv

theorem recut_bits (h : Valid u f K) (he : Shorter K.stop e) :
    Kit.bits f (K.recut e) = Kit.bits f K := by
  funext i
  unfold Kit.bits
  rw [recut_velocity h he]
  rfl

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Valid.truth
#print axioms SphereQ.Attachments.recut_bits
