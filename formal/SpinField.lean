import Spin
import Lift

/-!
# Smooth rotation fields on the unit two-sphere

Combining the polynomial formulas with the line-lifting construction
gives a path through rotations. In particular the restriction of every
intermediate linear map to the tangent bundle is injective.
-/

noncomputable section
open scoped Manifold ContDiff
namespace SphereQ

variable {A : S → Mat}

theorem spin_field_lift (hf : field A) (hr : ∀ x, Rot (A x)) :
    ∃ q : S → W, ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q ∧
      (∀ x, ‖q x‖ = 1) ∧ (∀ x, spin (q x) = A x) := by
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,LineMap) ∞ (pick ∘ A) := pick_smooth.contMDiff.comp hf
  obtain ⟨q,hq,hm,hn⟩ := spin_lift (pick ∘ A) hs (fun x => pick_lines (hr x))
  exact ⟨q,hq,hn,fun x => spin_pick (hr x) (hm x) (hn x)⟩

/-- The homotopy has constant tails at both endpoints. -/
theorem spin_field_contraction (hf : field A) (hr : ∀ x, Rot (A x)) :
    ∃ H : ℝ → S → Mat, ContMDiff Scene 𝓘(ℝ,Mat) ∞ (Function.uncurry H) ∧
      (∀ t x, Rot (H t x)) ∧
      (∀ t ≤ 0, H t = A) ∧
      (∀ t ≥ 1, H t = fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨q,hq,hn,he⟩ := spin_field_lift hf hr
  have hne (x : S) : q x ≠ 0 := norm_ne_zero_iff.mp ((hn x).trans_ne one_ne_zero)
  have hi : ‖identitySpin‖ = 1 := by simp [identitySpin]
  obtain ⟨F,hs,hz,h0,h1⟩ := Lifting.nonvanishing_path hq
    (contMDiff_const (c := identitySpin)) hne (fun _ => norm_ne_zero_iff.mp (hi.trans_ne one_ne_zero))
  have hu : ContMDiff Scene 𝓘(ℝ,W) ∞ (Lifting.unit ∘ Function.uncurry F) := by
    rintro ⟨t,x⟩
    exact (Lifting.unit_smooth (hz t x)).contMDiffAt.comp (t,x) (f := Function.uncurry F) (hs (t,x))
  refine ⟨fun t x => spin (Lifting.unit (F t x)),spin_smooth.contMDiff.comp hu,?_,?_,?_⟩
  · intro t x
    apply spin_rotation
    rw [Lifting.unit,norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz t x))]
  · intro t ht
    funext x
    simp [h0 t ht,Lifting.unit,hn,he]
  · intro t ht
    funext x
    simp [h1 t ht,Lifting.unit,hi,spin_identity]

theorem spin_field_path (hf : field A) (hr : ∀ x, Rot (A x)) :
    FieldPath A (fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨H,hH,hR,h0,h1⟩ := spin_field_contraction hf hr
  refine ⟨H,hH,?_,h0 0 le_rfl,h1 1 le_rfl⟩
  intro t x v _ hv
  have h := (hR t x).1 v v
  rw [hv,inner_zero_left] at h
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h.symm

end SphereQ
end
#print axioms SphereQ.spin_field_path
