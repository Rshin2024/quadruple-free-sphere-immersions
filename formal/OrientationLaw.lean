import OrientationAtlas

/-! # The two chart determinants change by the same factor -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open TestSpheres (det orientation)
open Mount (e₁ e₂)
open Tubes (Section J)

abbrev PlaneMap := P →L[ℝ] P

def jac (M : PlaneMap) := (M e₁) 0 * (M e₂) 1 - (M e₂) 0 * (M e₁) 1

theorem det_plane (v : Y) (A : P →L[ℝ] Y) (p q : P) :
    det v (A p) (A q) = det v (A e₁) (A e₂) * (p 0 * q 1 - q 0 * p 1) := by
  rw [WallSwitch.expansion A p,WallSwitch.expansion A q]
  simp only [det,e₁,e₂,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {a a' : P → S} {p q : P} {f : Map} {u : U} {K : Kit}
  {v : Y} {b : Bool} {g : P → P}

theorem pressure_change (hf : Imm f) (ha' : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a')
    (hg : ContDiffAt ℝ ∞ g p) (he : a =ᶠ[𝓝 p] a' ∘ g) (v : Y) :
    pressure f a p v = pressure f a' (g p) v * jac (fderiv ℝ g p) := by
  have hcomp : f ∘ a =ᶠ[𝓝 p] (f ∘ a') ∘ g := he.fun_comp f
  have hd := (hf.1.comp ha').contDiff.differentiable (by simp) (g p)
  unfold pressure
  rw [hcomp.fderiv_eq,fderiv_comp p hd (hg.differentiableAt (by simp))]
  exact det_plane v (fderiv ℝ (f ∘ a') (g p)) (fderiv ℝ g p e₁) (fderiv ℝ g p e₂)

theorem polar_change (ha' : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a')
    (hg : ContDiffAt ℝ ∞ g p) (he : a =ᶠ[𝓝 p] a' ∘ g) :
    polar a p = polar a' (g p) * jac (fderiv ℝ g p) := by
  have h := pressure_change outward_regular ha' hg he (outward (a p))
  change pressure outward a p (outward (a p)) = _
  rw [h,he.eq_of_nhds]
  rfl

theorem polar_comp (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hg : ContDiffAt ℝ ∞ g p) :
    polar (a ∘ g) p = polar a (g p) * jac (fderiv ℝ g p) :=
  polar_change ha hg EventuallyEq.rfl

/-- Test the sign using any parametrization with the given basepoint. -/
def Side (f : Map) (a : P → S) (p : P) (v : Y) (b : Bool) : Prop :=
  0 < -orientation b * pressure f a p v * polar a p

theorem side_iff (hf : Imm f) (ha' : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a')
    (hg : ContDiffAt ℝ ∞ g p) (he : a =ᶠ[𝓝 p] a' ∘ g) (hn : polar a p ≠ 0) :
    Side f a p v b ↔ Side f a' (g p) v b := by
  have hp := polar_change ha' hg he
  rw [hp] at hn
  have hj := (mul_ne_zero_iff.mp hn).2
  unfold Side
  rw [hp,pressure_change hf ha' hg he,show
    -orientation b * (pressure f a' (g p) v * jac (fderiv ℝ g p)) *
        (polar a' (g p) * jac (fderiv ℝ g p)) =
    (-orientation b * pressure f a' (g p) v * polar a' (g p)) *
        jac (fderiv ℝ g p) ^ 2 by ring]
  exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hj)

theorem side_param (hf : Imm f) (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hn : polar a p ≠ 0) :
    Side f a p v b ↔ Side f (param (a p)) 0 v b := by
  obtain ⟨hs,he⟩ := chart_comp (p:=p) ha (mem_chart_source P (a p))
  have h := side_iff (v:=v) (b:=b) hf (param_smooth _) hs he hn
  rw [Function.comp_apply,show chartAt P (a p) (a p) = 0 from center_zero _] at h
  exact h

theorem side_invariant (hf : Imm f)
    (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (ha' : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a')
    (hn : polar a p ≠ 0) (hn' : polar a' q ≠ 0) (he : a p = a' q) :
    Side f a p v b ↔ Side f a' q v b := by
  rw [side_param hf ha hn,side_param hf ha' hn',he]

theorem Valid.polar_ne (h : Valid u f K) (hf : Imm f) (i : J) :
    polar (K.foot i) 0 ≠ 0 :=
  Attachments.polar_ne (h.smooth_foot i)
    (transfer_rank (h.smooth_foot i) hf outward_regular
      (h.regular_foot i _ (by simpa using h.rim_pos i)))

theorem Valid.signed_iff (h : Valid u f K) (hf : Imm f) (i : J)
    (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (hn : polar a p ≠ 0)
    (he : K.foot i 0 = a p) :
    Signed f K i b ↔ Side f a p (K.velocity i) b :=
  side_invariant hf (h.smooth_foot i) ha (h.polar_ne hf i) hn he

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.side_invariant
#print axioms SphereQ.Attachments.Valid.signed_iff
