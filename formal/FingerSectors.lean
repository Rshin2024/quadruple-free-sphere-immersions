import FingerLevels
import ConvertCalibration

/-! # Realizing any sign assignment at the three old sheets -/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (polar)
open SphereQ.Convert (site eventNormal eventBits)
open TestSpheres (orientation)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}
  {b : Fin 3 → Bool} (M : EventModel F t (K.tube 0) K.four A ε)

def position (y X : Y) : World := (0,X-y)

theorem position_smooth (y : Y) : ContDiff ℝ ∞ (position y) :=
  contDiff_const.prodMk (contDiff_id.sub contDiff_const)

@[simp] theorem position_center (y : Y) : position y y = 0 := by simp [position]

theorem position_tendsto (y : Y) : Tendsto (position y) (𝓝 y) (𝓝 0) := by
  simpa using (position_smooth y).continuous.tendsto y

theorem level_old (hf : ∀ s z, z ∉ K.support → F s z = f z) (i : Fin 3) :
    ∀ᶠ x in 𝓝 (K.points i), levels M i (f x) = 0 := by
  have ht : Tendsto (position (K.tube 0) ∘ f) (𝓝 (K.points i)) (𝓝 0) := by
    have hh : Tendsto f (𝓝 (K.points i)) (𝓝 (K.tube 0)) := by
      simpa only [K.mark.value] using K.good.imm.1.continuous.tendsto (K.points i)
    exact (position_tendsto _).comp hh
  filter_upwards [ht.eventually M.local_fibres,(M.patches.open_sets _).mem_nhds
    (includes_point M i),old_patch hf i t] with x hx hu he
  have h₀ : M.G (position (K.tube 0) (f x)) (M.q (sheet_index M i)) = 0 := by
    apply (hx.2 (sheet_index M i)).iff.mpr
    exact ⟨x,hu,by simp [position,based,he]⟩
  simp only [sheet_index,M.order.first,Equiv.apply_symm_apply,position] at h₀
  rw [levels,h₀,mul_zero]

theorem level_exact (hf : ∀ s z, z ∉ K.support → F s z = f z) :
    ∀ᶠ X in 𝓝 (K.tube 0), X ∈ range f ↔ ∃ i, levels M i X = 0 := by
  filter_upwards [(position_tendsto _).eventually (old_fibres M hf)] with X hX
  simp only [position] at hX
  have hx' : K.tube 0 + (X-K.tube 0) = X := by abel
  rw [hx'] at hX
  rw [hX]
  refine exists_congr fun i => ?_
  have hn : ε i ≠ 0 := by rcases M.octant i with h|h <;> rw [h] <;> norm_num
  rw [levels,mul_eq_zero,or_iff_right hn]

theorem normal_formula (i : Fin 3) :
    fderiv ℝ (levels M i) (K.tube 0) (K.normal i) = ε i * axialSign K A i := by
  have hh := (Convert.level_deriv M i.castSucc 0 M.transverse.smooth.at_zero).fderiv
  simp only [Convert.split_first,M.derivative,Prod.snd_zero,
    Prod.fst_zero,add_zero] at hh
  have he : levels M i = Convert.eventLevel M i.castSucc 0 := by
    funext X; rw [levels,Convert.eventLevel,Convert.split_first]
  rw [he,hh];rfl

theorem level_octant (hf : ∀ s z, z ∉ K.support → F s z = f z)
    (hb : DirectionChoice K A b ε) : Octant K b (levels M) := by
  refine ⟨?_,?_,level_old M hf,level_exact M hf,?_⟩
  · intro i
    have hg : ContDiffAt ℝ ∞ M.G (position (K.tube 0) (K.tube 0)) := by
      rw [position_center];exact M.transverse.smooth.at_zero
    exact contDiffAt_const.mul ((contDiff_apply ℝ ℝ i.castSucc).comp_contDiffAt _
      (hg.comp _ (position_smooth _).contDiffAt))
  · intro i
    rw [levels,sub_self,show ((0,0):World)=0 from rfl,M.transverse.zero,Pi.zero_apply,mul_zero]
  · intro i
    rw [normal_formula]
    exact hb i

theorem first_signs (hf : ∀ s z, z ∉ K.support → F s z = f z)
    (hb : DirectionChoice K A b ε) (i : Fin 3) :
    eventBits M i.castSucc = b (M.p i) := by
  apply Bool.eq_iff_iff.mpr
  rw [Convert.event_first, mul_assoc,← axial_eq hf (M.p i) t A]
  have hp := hb (M.p i)
  cases he : b (M.p i) <;> rw [he] at hp <;> simp [orientation] at hp ⊢ <;> linarith

end SphereQ.Finger
end
#print axioms SphereQ.Finger.level_octant
#print axioms SphereQ.Finger.first_signs
