import LobesRotation

/-!
# Folding one cap into the fixed part of the sphere

The fold fixes the region s ≤ 1/8, and its whole image has s < 1/4.
This lets us correct a path of formal derivatives without any boundary
framing assumption.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function Filter Topology
open Orthogonalize (triple)
open scoped Manifold ContDiff RealInnerProductSpace

def foldWeight (s : ℝ) := Real.smoothTransition (16*s-2)
def folded (x : S) : V :=
  triple ((1-2*foldWeight (lat x))*lat x) (x.val 1) (x.val 2)

theorem foldw_smooth : ContDiff ℝ ∞ foldWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem folded_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ folded := by
  have hf : ContDiff ℝ ∞ (fun s => (1-2*foldWeight s)*s) :=
    (contDiff_const.sub (contDiff_const.mul foldw_smooth)).mul contDiff_id
  exact Orthogonalize.triple_smooth (hf.contMDiff.comp lat_smooth)
    (Orthogonalize.coord_smooth unit_smooth 1) (Orthogonalize.coord_smooth unit_smooth 2)

theorem folded_low {x : S} (hx : lat x ≤ 1/8) : folded x = unit x := by
  have hz : foldWeight (lat x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  ext i
  fin_cases i <;> simp [folded,hz,unit,lat] at *
  rfl

theorem folded_out {x : S} (hx : 3/16 ≤ lat x) : folded x 0 = -lat x := by
  have hz : foldWeight (lat x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [folded,Orthogonalize.triple_zero,hz]
  ring

theorem folded_norm (x : S) :
    ‖folded x‖^2 = (folded x 0)^2 + 1 - lat x ^ 2 := by
  have h : lat x ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := Orthogonalize.unit_sum x
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [show folded x 1 = x.val 1 by simp [folded],show folded x 2 = x.val 2 by simp [folded]]
  linarith

theorem folded_bound (x : S) : 0 < ‖folded x‖ ∧ folded x 0 < ‖folded x‖/4 := by
  rcases le_or_gt (lat x) (1/8) with hl|hl
  · rw [folded_low hl,show ‖unit x‖ = 1 from unit_length x]
    change 0 < (1:ℝ) ∧ lat x < 1/4
    exact ⟨one_pos,by linarith⟩
  have hn := folded_norm x
  rcases le_or_gt (3/16) (lat x) with hu|hu
  · rw [folded_out hu] at hn ⊢
    have h : 0 < ‖folded x‖ := by nlinarith [norm_nonneg (folded x)]
    exact ⟨h,by linarith⟩
  have h : (3:ℝ)/4 < ‖folded x‖ := by
    nlinarith [sq_nonneg (folded x 0),norm_nonneg (folded x)]
  have hq : folded x 0 ≤ lat x := by
    rw [folded,Orthogonalize.triple_zero]
    nlinarith [mul_nonneg (show 0 ≤ lat x by linarith)
      (show 0 ≤ foldWeight (lat x) from Real.smoothTransition.nonneg _)]
  exact ⟨by linarith,by linarith⟩

def fold (x : S) : S :=
  ⟨‖folded x‖⁻¹ • folded x,normed_on (norm_pos_iff.mp (folded_bound x).1)⟩

theorem fold_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ fold := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : ∀ x, folded x ≠ 0 := fun x => norm_pos_iff.mp (folded_bound x).1
  exact (Orthogonalize.normalize_smooth folded_smooth hn).codRestrict_sphere (n := 2)
    (fun x => normed_on (hn x))

theorem fold_fixed {x : S} (hx : lat x ≤ 1/8) : fold x = x := by
  apply Subtype.ext
  change ‖folded x‖⁻¹ • folded x = x.val
  rw [folded_low hx,show ‖unit x‖ = 1 from unit_length x,inv_one,one_smul]

theorem fold_image (x : S) : lat (fold x) < 1/4 := by
  change ‖folded x‖⁻¹ * (folded x 0) < 1/4
  rw [inv_mul_lt_iff₀ (folded_bound x).1]
  linarith [(folded_bound x).2]

end SphereQ.Lobes
