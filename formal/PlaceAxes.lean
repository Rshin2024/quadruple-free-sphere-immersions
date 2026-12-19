import PlaceEquivariance
import RelationData

/-!
# Matching the three ordinary bits with either orientation of the chart

A cycle suffices for two binary triples with the same number of true
entries. A preliminary transposition gives the opposite determinant.
The fourth position is fixed in all cases.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open Insertion (count FourBits)
open Mount (volume E₀ E₁ E₂)

namespace Axes

def keep : Axes :=
  ⟨Equiv.refl _,rfl,ContinuousLinearEquiv.refl _ _,fun _ => rfl,fun _ => rfl⟩

def follow (A B : Axes) : Axes where
  π := A.π.trans B.π
  bubble := by simp [A.bubble,B.bubble]
  linear := A.linear.trans B.linear
  norm x := (B.norm (A.linear x)).trans (A.norm x)
  axis i := by simp [A.axis,B.axis]

def flip : Axes where
  π := Equiv.swap 1 2
  bubble := by decide
  linear := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  norm x := by
    change x.1^2 + x.2.2^2 + x.2.1^2 = x.1^2 + x.2.1^2 + x.2.2^2
    ring
  axis i := by fin_cases i <;> rfl

def rotation : Y ≃L[ℝ] Y where
  toFun v := (v.2.2,v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  continuous_invFun := continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)

def cycle : Axes where
  π := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  bubble := by decide
  linear := rotation
  norm x := by
    change x.2.2^2 + x.1^2 + x.2.1^2 = x.1^2 + x.2.1^2 + x.2.2^2
    ring
  axis i := by fin_cases i <;> rfl

def parity (A : Axes) := volume A.linear.toContinuousLinearMap

theorem parity_follow (A B : Axes) : (A.follow B).parity = B.parity * A.parity :=
  Mount.det_map B.linear.toContinuousLinearMap (A.linear E₀) (A.linear E₁) (A.linear E₂)

theorem parity_keep : keep.parity = 1 := by
  change TestSpheres.det E₀ E₁ E₂ = _
  norm_num [TestSpheres.det,E₀,E₁,E₂]

theorem parity_flip : flip.parity = -1 := by
  change TestSpheres.det E₀ E₂ E₁ = _
  norm_num [TestSpheres.det,E₀,E₁,E₂]

theorem parity_cycle : cycle.parity = 1 := by
  change TestSpheres.det E₁ E₂ E₀ = _
  norm_num [TestSpheres.det,E₀,E₁,E₂]

theorem binary : ∀ a b c d e f : Bool,
    a.toNat + b.toNat + c.toNat = d.toNat + e.toNat + f.toNat →
      (a = d ∧ b = e ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨ (a = f ∧ b = d ∧ c = e) := by
  decide

theorem rotate_bits {a b : FourBits} (hc : count a = count b) (hb : a 3 = b 3) :
    ∃ A : Axes, A.parity = 1 ∧ a = b ∘ A.π := by
  unfold count at hc
  rw [Fin.sum_univ_four,Fin.sum_univ_four,hb] at hc
  rcases binary _ _ _ _ _ _ (Nat.add_right_cancel hc) with
    ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · refine ⟨keep,parity_keep,?_⟩
    funext i;fin_cases i;exact h₁;exact h₂;exact h₃;exact hb
  · refine ⟨cycle,parity_cycle,?_⟩
    funext i;fin_cases i;exact h₁;exact h₂;exact h₃;exact hb
  · refine ⟨cycle.follow cycle,by rw [parity_follow,parity_cycle,one_mul],?_⟩
    funext i;fin_cases i;exact h₁;exact h₂;exact h₃;exact hb

theorem permute_count (b : FourBits) (A : Axes) : count (b ∘ A.π) = count b :=
  Equiv.sum_comp A.π (fun i => (b i).toNat)

theorem reverse_bits {a b : FourBits} (hc : count a = count b) (hb : a 3 = b 3) :
    ∃ A : Axes, A.parity = -1 ∧ a = b ∘ A.π := by
  obtain ⟨A,ha,h⟩ := rotate_bits (b:=b ∘ flip.π) (hc.trans (permute_count b flip).symm)
    (by rw [comp_apply,flip.bubble];exact hb)
  exact ⟨A.follow flip,by rw [parity_follow,parity_flip,ha,mul_one],h⟩

end Axes

def handed (K : Kit) := volume (fderiv ℝ K.room.toWorld 0)

theorem handed_ne (K : Kit) : handed K ≠ 0 := Mount.volume_nonzero _ _

theorem handed_rename (K : Kit) (A : Axes) (U : Angles) :
    handed (K.rename A U) = handed K * A.parity := by
  change volume (fderiv ℝ (K.room.toWorld ∘ A.linear) 0) = _
  rw [fderiv_comp 0 (K.room.smooth.differentiable (by simp) _) A.linear.differentiableAt,
    A.linear.fderiv,map_zero]
  exact Mount.det_map (fderiv ℝ K.room.toWorld 0)
    (A.linear E₀) (A.linear E₁) (A.linear E₂)

theorem match_axes (K N : Kit) (a b : FourBits) (hc : count a = count b) (hb : a 3 = b 3) :
    ∃ A : Axes, a = b ∘ A.π ∧ ∀ U : Angles, 0 < handed K * handed (N.rename A U) := by
  rcases lt_or_gt_of_ne (mul_ne_zero (handed_ne K) (handed_ne N)) with h|h
  · obtain ⟨A,ha,he⟩ := Axes.reverse_bits hc hb
    exact ⟨A,he,fun U => by rw [handed_rename,ha];linarith⟩
  obtain ⟨A,ha,he⟩ := Axes.rotate_bits hc hb
  exact ⟨A,he,fun U => by rw [handed_rename,ha,mul_one];exact h⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.match_axes
