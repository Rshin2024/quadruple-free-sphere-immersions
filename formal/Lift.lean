import LiftCone
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Lifting and contracting smooth spinor fields on the two-sphere

The lifted spinor has unit length. A common omitted direction for two
smooth fields lets us interpolate between them in two straight stages,
with smooth pauses at the ends and the intermediate direction. The
homotopy is nonvanishing at every real time.
-/

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace SphereQ
namespace Lifting

theorem segment_ne {u v : W} (hu : u ≠ 0) (hv : ∀ r : ℝ, v ≠ r • u) (s : ℝ) :
    (1-s) • u + s • v ≠ 0 := by
  by_cases hs : s = 0
  · simpa [hs] using hu
  intro he
  apply hv (s⁻¹ * (-(1-s)))
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hs]

def rise (t : ℝ) := Real.smoothTransition (2*t)

theorem rise_smooth : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

def through (q r : S → W) (v : W) (t : ℝ) (x : S) :=
  (1 - rise t) • q x + (1 - rise (1-t)) • r x + (rise t + rise (1-t) - 1) • v

variable {q r : S → W}

theorem through_smooth (hq : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q)
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ r) (v : W) :
    ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry (through q r v)) := by
  have ha : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × S => rise z.1) :=
    rise_smooth.contMDiff.comp contMDiff_fst
  have hb : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × S => rise (1-z.1)) :=
    (rise_smooth.comp (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst
  have hone : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ × S => (1 : ℝ)) := contMDiff_const
  exact (((hone.sub ha).smul (hq.comp contMDiff_snd)).add
    ((hone.sub hb).smul (hr.comp contMDiff_snd))).add
      (((ha.add hb).sub hone).smul (contMDiff_const (c := v)))

theorem through_ne (hq : ∀ x, q x ≠ 0) (hr : ∀ x, r x ≠ 0)
    {v : W} (h₁ : ∀ x, ∀ s : ℝ, v ≠ s • q x) (h₂ : ∀ x, ∀ s : ℝ, v ≠ s • r x)
    (t : ℝ) (x : S) : through q r v t x ≠ 0 := by
  unfold through
  rcases le_total t (1/2) with h|h
  · have ht : rise (1-t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [ht,sub_self,zero_smul,add_zero,add_sub_cancel_right]
    exact segment_ne (hq x) (h₁ x) _
  · have ht : rise t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [ht,sub_self,zero_smul,zero_add,add_sub_cancel_left]
    exact segment_ne (hr x) (h₂ x) _

theorem through_before (q r : S → W) (v : W) {t : ℝ} (ht : t ≤ 0) :
    through q r v t = q := by
  have h₁ : rise t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₂ : rise (1-t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  funext x
  simp [through,h₁,h₂]

theorem through_after (q r : S → W) (v : W) {t : ℝ} (ht : 1 ≤ t) :
    through q r v t = r := by
  have h₁ : rise t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h₂ : rise (1-t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  funext x
  simp [through,h₁,h₂]

/-- A smooth path in the punctured spinor space with constant tails.
It can be used for two arbitrary nonvanishing smooth fields. -/
theorem nonvanishing_path (hs : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q)
    (ht : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ r)
    (hq : ∀ x, q x ≠ 0) (hr : ∀ x, r x ≠ 0) :
    ∃ H : ℝ → S → W, ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry H) ∧
      (∀ t x, H t x ≠ 0) ∧ (∀ t ≤ 0, H t = q) ∧ (∀ t ≥ 1, H t = r) := by
  obtain ⟨v,h₁,h₂⟩ := common_omission hs ht
  exact ⟨through q r v,through_smooth hs ht v,through_ne hq hr h₁ h₂,
    fun _ => through_before _ _ _,fun _ => through_after _ _ _⟩

end Lifting

theorem spin_contract (q : S → W) (hs : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q)
    (hq : ∀ x, ‖q x‖ = 1) :
    ∃ H : ℝ → S → W, ContMDiff Scene 𝓘(ℝ,W) ∞ (Function.uncurry H) ∧
      (∀ t x, H t x ≠ 0) ∧ H 0 = q ∧ H 1 = fun _ => identitySpin := by
  have hn (x) : q x ≠ 0 := norm_ne_zero_iff.mp ((hq x).trans_ne one_ne_zero)
  have hi : identitySpin ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [identitySpin]
  obtain ⟨H,hH,hne,h₀,h₁⟩ := Lifting.nonvanishing_path hs
    (contMDiff_const (c := identitySpin)) hn (fun _ => hi)
  exact ⟨H,hH,hne,h₀ 0 le_rfl,h₁ 1 le_rfl⟩

end SphereQ
end
#print axioms SphereQ.spin_lift
#print axioms SphereQ.spin_contract
