import OrthoSmooth

/-!
# Deforming an injective tangent-bundle map to a field of rotations

The straight interpolation starts at the given field.
On every tangent plane it agrees with the interpolation from the positive
completion, whose determinant stays positive at every time.
-/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ
namespace Orthogonalize


def deform (A B : S → Mat) (t : ℝ) (x : S) : Mat :=
  (1-Real.smoothTransition t) • A x + Real.smoothTransition t • B x

theorem deform_smooth {A B : S → Mat} (hA : field A) (hB : field B) :
    ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry (deform A B)) := by
  have ht : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × S => Real.smoothTransition z.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hA' : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (fun z : ℝ × S => A z.2) :=
    ContMDiff.comp hA contMDiff_snd
  have hB' : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (fun z : ℝ × S => B z.2) :=
    ContMDiff.comp hB contMDiff_snd
  exact (((contMDiff_const (c:=(1:ℝ))).sub ht).smul hA').add (ht.smul hB')

def rotation (A : S → Mat) (x : S) := qr (complete (A x) x.val)

theorem deform_mono {A : S → Mat} (hi : BundleMono A) (hz : ∀ x, A x x.val = 0) (t : ℝ) :
    BundleMono (deform A (rotation A) t) := by
  intro x v hv h
  let s := Real.smoothTransition t
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hin := injective_of_pos (interpolate_pos (complete_pos hi hz x) hs)
  apply hin
  rw [map_zero,add_apply,smul_apply,smul_apply,tangent _ _ _ hv]
  exact h

end Orthogonalize

open Orthogonalize

theorem to_rotation (A : S → Mat) (hs : field A) (hi : BundleMono A)
    (hz : ∀ x, A x x.val = 0) :
    ∃ B : S → Mat, field B ∧ (∀ x, Rot (B x)) ∧ FieldPath A B := by
  have hB : field (rotation A) := qr_smooth (complete_smooth hs) (complete_pos hi hz)
  refine ⟨rotation A,hB,fun x => qr_rot (complete_pos hi hz x),
    deform A (rotation A),deform_smooth hs hB,deform_mono hi hz,?_,?_⟩
  · funext x
    simp [deform]
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,zero_smul]
    rfl
  · funext x
    simp [deform]
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,zero_smul]
    rfl

end SphereQ
end
#print axioms SphereQ.to_rotation
