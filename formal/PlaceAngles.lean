import PlaceAxes

/-! # Orientation matching at the source disks -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open Insertion (count FourBits)
open Mount (e₁ e₂)
open WallSwitch (vec)

def mirrorPlane : P ≃L[ℝ] P where
  toFun p := vec (p 1,p 0)
  invFun p := vec (p 1,p 0)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by rw [← map_add];rfl
  map_smul' r p := by rw [RingHom.id_apply,← map_smul];rfl
  continuous_toFun := vec.continuous.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
  continuous_invFun := vec.continuous.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))

theorem mirror_length (p : P) : ‖mirrorPlane p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm,plane_norm]
  exact add_comm _ _

theorem mirror_jac : jac mirrorPlane.toContinuousLinearMap = -1 := by
  change (0:ℝ)*0 - 1*1 = -1
  norm_num

theorem mirror_polar {a : P → S} (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) :
    polar (a ∘ mirrorPlane) 0 = -polar a 0 := by
  rw [polar_comp ha mirrorPlane.contDiff.contDiffAt,mirrorPlane.fderiv,map_zero,mirror_jac,
    mul_neg_one]

variable {u : U} {f g : Map} {K N : Kit} {k j : Width} {x y : Classes u}

theorem turn_for {a d : P → S} (hd : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ d)
    (ha : polar a 0 ≠ 0) (hn : polar d 0 ≠ 0) :
    ∃ M : P ≃L[ℝ] P, (∀ p, ‖M p‖ = ‖p‖) ∧ 0 < polar a 0 * polar (d ∘ M) 0 := by
  rcases lt_or_gt_of_ne (mul_ne_zero ha hn) with h|h
  · exact ⟨mirrorPlane,mirror_length,by rw [mirror_polar hd,mul_neg];exact neg_pos.mpr h⟩
  exact ⟨ContinuousLinearEquiv.refl _ _,fun _ => rfl,h⟩

theorem match_angles (h : Valid u f K) (h' : Valid u g N)
    (hf : Imm f) (hg : Imm g) (A : Axes) :
    ∃ B : Angles, ∀ i, 0 < polar (K.foot i) 0 * polar ((N.rename A B).foot i) 0 := by
  choose M hM hP using fun i => turn_for (h'.smooth_foot (A.π i))
    (h.polar_ne hf i) (h'.polar_ne hg (A.π i))
  exact ⟨⟨M,hM⟩,hP⟩

def Like (f : Map) (K : Kit) (g : Map) (N : Kit) :=
  count (K.bits f) = count (N.bits g) ∧ K.bits f 3 = N.bits g 3

structure Aligned (f : Map) (K : Kit) (g : Map) (N : Kit) : Prop where
  bits : K.bits f = N.bits g
  ambient : 0 < handed K * handed N
  feet : ∀ i, 0 < polar (K.foot i) 0 * polar (N.foot i) 0

theorem align (h : Valid u f K) (h' : Valid u g N) (hf : Imm f) (hg : Imm g)
    (hj : Fits N j) (hy : Represents u g N j y) (he : Like f K g N) :
    ∃ N' j', Valid u g N' ∧ Fits N' j' ∧ Represents u g N' j' y ∧
      N'.center = N.center ∧ Aligned f K g N' := by
  obtain ⟨A,ha,hA⟩ := match_axes K N _ _ he.1 he.2
  obtain ⟨B,hB⟩ := match_angles h h' hf hg A
  exact ⟨N.rename A B,_,h'.rename hg A B,hj.rename A B,hy.rename h' hg A B,
    Kit.rename_center _ _ _,ha.trans (h'.rename_bits hg A B).symm,hA B,hB⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.align
