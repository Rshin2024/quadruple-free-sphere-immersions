import PlacementSigns
import PlacementInverse

/-! # Positive and negative sides of a moving immersed disk -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open TestSpheres (det orientation)
open Mount (e₁ e₂)
open WallSwitch (nvec normal_pos normal_perp)
open Sleeves (columns Frame)
open Tubes (Section J)

variable {A : Frame} {v : Y} {a : P → S} {p : P} {f : Map} {u : U} {K : Kit}

theorem dot_law (w v : Y) (A : Frame) (z : Section) :
    dot w (columns v A z) = z.1 * dot w v + dot w (A z.2) := by
  simp [Sleeves.columns_apply,dot]; ring

theorem rank_of_dot (hi : Injective A) {w : Y}
    (ho : ∀ p, dot w (A p) = 0) (hn : dot w v ≠ 0) :
    Injective (columns v A) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,p⟩ h
  have hd := congrArg (dot w) h
  rw [dot_law,ho,add_zero,show dot w 0 = 0 by simp [dot]] at hd
  have ht : t = 0 := (mul_eq_zero.mp hd).resolve_right hn
  subst t
  simp only [Sleeves.columns_apply,zero_smul,zero_add] at h
  exact Prod.ext rfl (hi (h.trans (map_zero A).symm))

theorem dot_nvec (v : Y) (A : Frame) : dot (nvec A) v = det v (A e₁) (A e₂) := by
  rw [Mount.det_cross]
  change dot _ v = dot v (nvec A)
  unfold dot; ring

theorem rank_of_nonzero (hi : Injective A) (hd : det v (A e₁) (A e₂) ≠ 0) :
    Injective (columns v A) :=
  rank_of_dot hi (w:=nvec A) (normal_perp A) ((dot_nvec _ _).trans_ne hd)

theorem nonzero_of_rank (h : Injective (columns v A)) : det v (A e₁) (A e₂) ≠ 0 := by
  have hs : Surjective (columns v A) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(columns v A).toLinearMap) (by
        simp [Y,P,Section,Module.finrank_prod])).mp h
  have hi : Injective A := by
    intro p q h'
    have he : columns v A (0,p) = columns v A (0,q) := by
      simp [Sleeves.columns_apply,h']
    have hp := congrArg Prod.snd (h he)
    exact hp
  obtain ⟨z,hz⟩ := hs (nvec A)
  intro he
  have hh : dot (nvec A) (nvec A) = 0 := by
    calc
      _ = dot (nvec A) (columns v A z) := congrArg _ hz.symm
      _ = 0 := by rw [dot_law,dot_nvec,he,mul_zero,zero_add];exact normal_perp A _
  exact (normal_pos hi).ne' hh

theorem outward_unit (x : S) : dot (outward x) (outward x) = 1 := by
  change x.val 0 * x.val 0 + x.val 1 * x.val 1 + x.val 2 * x.val 2 = 1
  simpa only [pow_two] using Orthogonalize.unit_sum x

theorem tangent_radial (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (p w : P) :
    dot (outward (a p)) (fderiv ℝ (outward ∘ a) p w) = 0 := by
  let g := outward ∘ a
  have h : ContDiff ℝ ∞ g := (outward_regular.1.comp ha).contDiff
  have hw : HasDerivAt (fun s : ℝ => p + s • w) w 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p).congr_deriv (one_smul _ _)
  have hd := ((h.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq
    (0:ℝ) hw (by simp)
  have h₁ : HasDerivAt (fun s : ℝ => (g (p+s • w)).1) (fderiv ℝ g p w).1 0 :=
    (HasFDerivAt.hasDerivAt hd.fst).congr_deriv (by simp)
  have h₂ : HasDerivAt (fun s : ℝ => (g (p+s • w)).2.1) (fderiv ℝ g p w).2.1 0 :=
    (HasFDerivAt.hasDerivAt hd.snd.fst).congr_deriv (by simp)
  have h₃ : HasDerivAt (fun s : ℝ => (g (p+s • w)).2.2) (fderiv ℝ g p w).2.2 0 :=
    (HasFDerivAt.hasDerivAt hd.snd.snd).congr_deriv (by simp)
  have he := ((h₁.mul h₁).add (h₂.mul h₂)).add (h₃.mul h₃)
  have hc : HasDerivAt (fun s : ℝ => dot (g (p+s • w)) (g (p+s • w))) 0 0 := by
    have hh : (fun s : ℝ => dot (g (p+s • w)) (g (p+s • w))) = fun _ => 1 := by
      funext s; exact outward_unit _
    rw [hh]
    exact hasDerivAt_const _ _
  have hu := he.unique hc
  change dot (g p) (fderiv ℝ g p w) = 0
  simp only [zero_smul,add_zero] at hu
  unfold dot
  simp only [g,comp_apply] at hu ⊢
  linarith

theorem polar_ne (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a)
    (hi : Injective (fderiv ℝ (outward ∘ a) p)) : polar a p ≠ 0 :=
  nonzero_of_rank (rank_of_dot hi (tangent_radial ha p) (by rw [outward_unit];exact one_ne_zero))

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.polar_ne
