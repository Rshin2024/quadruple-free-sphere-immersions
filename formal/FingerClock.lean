import FingerSlide

/-! # A smooth pole clock which is affine near the crossing time -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger.Shape

variable (K : Shape) {t : ℝ}

def affine (t : ℝ) := (t - 1/2)*K.h
def pole (t : ℝ) := mix (Real.smoothTransition (4*t-3))
  (mix (Real.smoothTransition (4*t)) (-K.radius) (K.affine t)) K.h
def phase (t : ℝ) := (K.pole t + K.radius)/(K.radius + K.h)

theorem pole_smooth : ContDiff ℝ ∞ K.pole := by
  have hl := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 4*t) from contDiff_const.mul contDiff_id)
  have hr := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 4*t-3) from (contDiff_const.mul contDiff_id).sub contDiff_const)
  have hs : ContDiff ℝ ∞ K.affine := (contDiff_id.sub contDiff_const).mul contDiff_const
  unfold pole mix
  exact ((contDiff_const.sub hr).mul (((contDiff_const.sub hl).mul contDiff_const).add
    (hl.mul hs))).add (hr.mul contDiff_const)

theorem phase_smooth : ContDiff ℝ ∞ K.phase :=
  (K.pole_smooth.add contDiff_const).div_const _

theorem pole_low (ht : t ≤ 0) : K.pole t = -K.radius := by
  simp [pole,mix,Real.smoothTransition.zero_of_nonpos (by linarith : 4*t ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : 4*t-3 ≤ 0)]

theorem pole_high (ht : 1 ≤ t) : K.pole t = K.h := by
  simp [pole,mix,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-3)]

theorem pole_middle (ht : t ∈ Icc (1/4:ℝ) (3/4)) : K.pole t = K.affine t := by
  simp [pole,mix,Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 4*t),
    Real.smoothTransition.zero_of_nonpos (by linarith [ht.2] : 4*t-3 ≤ 0)]

theorem pole_neg (ht : t < 1/2) : K.pole t < 0 := by
  have hh : K.affine t < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr ht) K.hpos
  rw [pole,Real.smoothTransition.zero_of_nonpos (by linarith : 4*t-3 ≤ 0)]
  have hx := mix_pos (Tubes.clock_mem (4*t)) K.positive (neg_pos.mpr hh)
  unfold mix at *
  linarith

theorem pole_pos (ht : 1/2 < t) : 0 < K.pole t := by
  have hh : 0 < K.affine t := mul_pos (sub_pos.mpr ht) K.hpos
  rw [pole,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t)]
  apply mix_pos (Tubes.clock_mem _) _ K.hpos
  simpa [mix] using hh

theorem pole_zero_iff (t : ℝ) : K.pole t = 0 ↔ t = 1/2 := by
  rcases lt_trichotomy t (1/2) with h|rfl|h
  · exact iff_of_false (K.pole_neg h).ne h.ne
  · rw [K.pole_middle (by norm_num : (1/2:ℝ) ∈ Icc (1/4:ℝ) (3/4))]
    simp [affine]
  exact iff_of_false (K.pole_pos h).ne' h.ne'

private theorem mix_interval {x y u v s : ℝ} (hs : s ∈ I)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : mix s x y ∈ Icc u v := by
  have hh := sub_nonneg.mpr hs.2
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 hh,mul_le_mul_of_nonneg_left hy.1 hs.1]
  linarith only [mul_le_mul_of_nonneg_left hx.2 hh,mul_le_mul_of_nonneg_left hy.2 hs.1]

theorem pole_range (t : ℝ) : K.pole t ∈ Icc (-K.radius) K.h := by
  have hl : -K.radius ≤ K.h := by linarith [K.hpos,K.positive]
  rcases le_or_gt t 0 with ht|ht
  · rw [K.pole_low ht];exact left_mem_Icc.mpr hl
  rcases le_or_gt 1 t with hh|hh
  · rw [K.pole_high hh];exact right_mem_Icc.mpr hl
  apply mix_interval (Tubes.clock_mem _) _ (right_mem_Icc.mpr hl)
  apply mix_interval (Tubes.clock_mem _) (left_mem_Icc.mpr hl)
  unfold affine
  constructor <;> nlinarith [K.hpos,K.hsmall]

theorem phase_range (t : ℝ) : K.phase t ∈ I := by
  have h₀ := add_pos K.positive K.hpos
  exact ⟨div_nonneg (by linarith [(K.pole_range t).1]) h₀.le,
    (div_le_one h₀).mpr (by linarith [(K.pole_range t).2])⟩

@[simp] theorem phase_zero : K.phase 0 = 0 := by simp [phase,K.pole_low le_rfl]
@[simp] theorem phase_one : K.phase 1 = 1 := by
  rw [phase,K.pole_high le_rfl,add_comm K.h,div_self (add_pos K.positive K.hpos).ne']

theorem push_pole (t : ℝ) : K.push (K.phase t) (-K.radius) = K.pole t := by
  rw [push,K.eject_pole,phase,mix]
  field_simp [(add_pos K.positive K.hpos).ne']
  ring

theorem pole_speed : HasDerivAt K.pole K.h (1/2) := by
  have hs : HasDerivAt K.affine K.h (1/2) :=
    (((hasDerivAt_id' (1/2:ℝ)).sub_const (1/2)).mul_const K.h).congr_deriv (one_mul _)
  exact hs.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Icc_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)
      (by norm_num : (1:ℝ)/2 < 3/4))).mono fun _ => K.pole_middle)

end SphereQ.Finger.Shape
end
#print axioms SphereQ.Finger.Shape.pole_speed
