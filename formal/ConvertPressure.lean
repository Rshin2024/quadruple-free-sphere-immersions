import ConvertMount
import OrientationKit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Comparing a tube velocity with a measured exterior ray

A defining function on physical space increases along the measured
ray and vanishes on the foot. The axis arrives from positive levels.
Expanding the measured ray in the velocity and the two foot tangents
then determines the sign, with the actual source orientation factor.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Convert
open Tubes (J Section)
open Attachments (Kit Valid Signed Side pressure polar twist)
open Mount (e₁ e₂)
open TestSpheres (det orientation)

theorem arriving_nonpos {g : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt g v t)
    (hz : g t = 0) (hp : ∀ᶠ s in 𝓝[<] t, 0 < g s) : v ≤ 0 := by
  apply le_of_tendsto (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin,hp] with s hs hpos
  rw [slope_def_field,hz,sub_zero]
  exact (div_neg_of_pos_of_neg hpos (sub_neg.mpr hs)).le

theorem det_decomposition (D : P →L[ℝ] Y) (v : Y) (t : ℝ) (p : P) :
    det (-(t • v + D p)) (D e₁) (D e₂) = -t * det v (D e₁) (D e₂) := by
  rw [WallSwitch.expansion D p]
  simp only [e₁,e₂,det,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {u : U} {f : Map} {K : Kit} {i : J} {β : Bool}

theorem signed_by_ray (h : Valid u f K) (hf : Imm f)
    {φ : Y → ℝ} (hd : DifferentiableAt ℝ φ (f (K.foot i 0)))
    (hz : ∀ᶠ p in 𝓝 0, φ (f (K.foot i p)) = 0)
    (hp : ∀ᶠ s in 𝓝[<] (K.stop i), 0 < φ (K.tube i (s,0)))
    {R : Y} (hr : 0 < fderiv ℝ φ (f (K.foot i 0)) R)
    (hs : Side f (K.foot i) 0 (-R) β) : Signed f K i β := by
  let E := fderiv ℝ φ (f (K.foot i 0))
  let D := fderiv ℝ (f ∘ K.foot i) 0
  let V := K.velocity i
  have hD (p : P) : E (D p) = 0 := by
    have ht : ContDiff ℝ ∞ (f ∘ K.foot i) := (hf.1.comp (h.smooth_foot i)).contDiff
    have hh := hd.hasFDerivAt.comp 0 (f := f ∘ K.foot i)
      (ht.differentiable (by simp) _).hasFDerivAt
    have he := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : P)).congr_of_eventuallyEq
      (show φ ∘ (f ∘ K.foot i) =ᶠ[𝓝 0] (fun _ => 0) from hz)
    exact DFunLike.congr_fun (hh.unique he) p
  have hV : E V ≤ 0 := by
    let g := fun s => K.tube i (s,0)
    have hg : ContDiff ℝ ∞ g :=
      (h.smooth i).comp (f := fun s => (s,0)) (contDiff_id.prodMk contDiff_const)
    have he : g (K.stop i) = f (K.foot i 0) :=
      h.base i 0 (by simpa using (h.rim_pos i).le)
    have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq (K.stop i)
      (hg.differentiable (by simp) _).hasDerivAt he.symm
    apply arriving_nonpos hh _ hp
    rw [comp_apply,he]
    exact hz.self_of_nhds
  let B := Sleeves.columns V D
  have hdim : Module.finrank ℝ Section = Module.finrank ℝ Y := by
    simp [Tubes.Section,P,Y,Module.finrank_prod]
  have ho : Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := B.toLinearMap)).mp (h.full i)
  obtain ⟨⟨t,p⟩,he⟩ := ho R
  change t • V + D p = R at he
  change 0 < E R at hr
  rw [← he,map_add,map_smul,hD,add_zero,smul_eq_mul] at hr
  have hneg : 0 < -t := neg_pos.mpr (by
    by_contra! hh
    exact hr.not_ge (mul_nonpos_of_nonneg_of_nonpos hh hV))
  change 0 < -orientation β * det (-R) (D e₁) (D e₂) * polar (K.foot i) 0 at hs
  rw [← he,det_decomposition] at hs
  apply (mul_pos_iff_of_pos_left hneg).mp
  change 0 < -t * (-orientation β * det V (D e₁) (D e₂) * polar (K.foot i) 0)
  linarith


variable {f₀ : Map} {x : S} (W : Mount.Window f₀ x u)

theorem source_polar (j : Fin 5) (p : P) :
    0 < orientation (twist x) * polar (W.source j) p := by
  let a := WallSwitch.patch x
  let g := fun p => W.scale • Mount.foot j p
  have ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a := by
    rw [show a = param x from Attachments.patch_eq_param x]
    exact param_smooth x
  have hg : ContDiff ℝ ∞ g := (contDiff_const (c := W.scale)).smul (Mount.foot_chart j).smooth
  have hd : HasFDerivAt g
      (W.scale • ((1/100 : ℝ) • ContinuousLinearMap.id ℝ P)) p :=
    ((((hasFDerivAt_id (𝕜 := ℝ) p).const_smul (1/100 : ℝ)).const_add (Mount.base j))).const_smul W.scale
  have hj : 0 < Attachments.jac (fderiv ℝ g p) := by
    rw [hd.fderiv]
    have hpos := W.scale_pos
    simp [Attachments.jac,e₁,e₂]
    positivity
  change 0 < orientation (twist x) * polar (a ∘ g) p
  rw [Attachments.polar_comp ha hg.contDiffAt,← mul_assoc]
  exact mul_pos (Attachments.polar_patch x _) hj

theorem radial_side (h : Valid u f K) (hf : Imm f) {j : Fin 5} {p : P} {R : Y}
    (he : K.foot i 0 = W.source j p)
    (hs : 0 < orientation β * pressure f (W.source j) p R) :
    Side f (K.foot i) 0 (-R) (xor (twist x) β) := by
  have hh := source_polar W j p
  have hn : polar (W.source j) p ≠ 0 := (mul_ne_zero_iff.mp hh.ne').2
  apply (Attachments.side_invariant hf (h.smooth_foot i) (W.source_smooth j)
    (h.polar_ne hf i) hn he).mpr
  have hneg : pressure f (W.source j) p (-R) = -pressure f (W.source j) p R := by
    simp only [pressure,det,Prod.fst_neg,Prod.snd_neg]
    ring
  have hxor : orientation (xor (twist x) β) = orientation (twist x) * orientation β := by
    cases twist x <;> cases β <;> norm_num [orientation]
  unfold Side
  rw [hneg,hxor]
  linarith [mul_pos hh hs]

end SphereQ.Convert
end
#print axioms SphereQ.Convert.signed_by_ray
#print axioms SphereQ.Convert.radial_side
