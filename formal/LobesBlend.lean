import LobesWeight

/-!
# The rounded horizontal bridge

The transverse gain on each half interpolates between a cylinder of
radius b and the factored circular profile. The circle itself has zero
radial speed at the critical latitude of the cubic. The blend makes the
radial speed strictly positive there.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology
open scoped ContDiff

def slope (B : ℝ → ℝ) (s : ℝ) := (1-s^2)*deriv B s - s*B s

theorem radial_speed {B : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ ∞ B s) :
    HasDerivAt (fun t => (1-t^2) * B t ^ 2) (2*B s * slope B s) s := by
  have hd : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by simpa using hasDerivAt_pow 2 s
  have he := (hd.const_sub 1).mul ((h.differentiableAt (by simp)).hasDerivAt.pow 2)
  have eq : 2*B s*slope B s = -(2*s)*B s^2 + (1-s^2)*(↑(2:ℕ)*B s^(2-1)*deriv B s) := by
    simp [slope]
    ring
  rw [eq]
  exact he

namespace Round
variable (R : Round) {s : ℝ}

def cylinder (s : ℝ) := R.b / Real.sqrt (1-s^2)
def half (s : ℝ) := R.cylinder s + R.weight s * (R.arc s - R.cylinder s)
def B (s : ℝ) := R.half |s|
def surface := revolve R.X R.B

theorem cylinder_pos (hl : -1 < s) (hu : s < 1) : 0 < R.cylinder s :=
  div_pos R.stem (Real.sqrt_pos.mpr (by nlinarith))

theorem cylinder_smooth (hl : -1 < s) (hu : s < 1) : ContDiffAt ℝ ∞ R.cylinder s := by
  have hp : 0 < 1-s^2 := by nlinarith
  exact contDiffAt_const.div
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'

theorem cylinder_radius (hl : -1 < s) (hu : s < 1) :
    Real.sqrt (1-s^2) * R.cylinder s = R.b := by
  rw [cylinder,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by nlinarith)).ne']

theorem cylinder_sq (hl : -1 < s) (hu : s < 1) :
    (1-s^2)*R.cylinder s^2 = R.b^2 := by
  rw [cylinder,div_pow,Real.sq_sqrt (by nlinarith),mul_div_cancel₀ _ (by nlinarith)]

theorem half_arc (hs : R.m+R.d ≤ s) : R.half s = R.arc s := by
  rw [half,R.weight_arc hs]
  ring

theorem half_flat (hs : s ≤ R.m-R.d) : R.half s = R.cylinder s := by
  rw [half,R.weight_flat hs,zero_mul,add_zero]

theorem half_positive (hs : 0 ≤ s) : 0 < R.half s := by
  rcases le_or_gt (R.m+R.d) s with h|h
  · rw [R.half_arc h]; exact R.arc_positive hs
  have hm := MarkedProfile.mix_pos (show R.weight s ∈ Icc (0:ℝ) 1 from R.weight_bounds s)
    (R.cylinder_pos (by linarith) (h.trans R.end_band)) (R.arc_positive hs)
  unfold half
  unfold MarkedProfile.mix at hm
  linarith only [hm]

theorem half_smooth (hs : 0 ≤ s) : ContDiffAt ℝ ∞ R.half s := by
  rcases lt_or_ge s 1 with he|he
  · have h := R.cylinder_smooth (by linarith : -1 < s) he
    exact h.add (R.weight_smooth.contDiffAt.mul ((R.arc_smooth hs).sub h))
  apply (R.arc_smooth hs).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (R.end_band.trans_le he)] with u hu
  exact R.half_arc hu.le

theorem B_positive (s : ℝ) : 0 < R.B s := R.half_positive (abs_nonneg s)

theorem B_flat (h : |s| ≤ R.m-R.d) : R.B s = R.cylinder s := by
  rw [B,R.half_flat h,cylinder,cylinder,sq_abs]

theorem B_arc (h : R.m+R.d ≤ |s|) : R.B s = R.arc |s| := R.half_arc h

theorem B_smooth : ContDiff ℝ ∞ R.B := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  rcases lt_trichotomy s 0 with hn|hz|hp
  · have h := (R.half_smooth (neg_nonneg.mpr hn.le)).comp s (f := fun t : ℝ => -t) contDiffAt_id.neg
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hn] with t ht
    exact congrArg R.half (abs_of_neg ht)
  · subst s
    apply (R.cylinder_smooth (by norm_num : (-1:ℝ) < 0) zero_lt_one).congr_of_eventuallyEq
    have h : |(0:ℝ)| < R.m - R.d := by rw [abs_zero]; linarith [R.narrow,R.turning]
    filter_upwards [continuous_id.continuousAt.abs.eventually_lt continuousAt_const h] with t ht
    exact R.B_flat ht.le
  · apply (R.half_smooth hp.le).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact congrArg R.half (abs_of_pos ht)

theorem B_even (s : ℝ) : R.B (-s) = R.B s := by simp [B]

theorem slope_odd (s : ℝ) : slope R.B (-s) = -slope R.B s := by
  have hd := ((R.B_smooth.differentiable (by simp) (-s)).hasDerivAt.comp
    (h := fun u : ℝ => -u) s (hasDerivAt_id' s).neg).deriv
  have he : R.B ∘ (fun u : ℝ => -u) = R.B := funext R.B_even
  rw [he] at hd
  rw [slope,slope,R.B_even,neg_sq]
  linear_combination (1-s^2)*hd

theorem turn_arc_zero : slope R.arc R.m = 0 := by
  have h := (radial_speed (R.arc_smooth R.turning.le)).deriv
  have he : (fun t => (1-t^2)*R.arc t^2) =ᶠ[𝓝 R.m] R.circularSq := by
    filter_upwards [eventually_gt_nhds R.turning] with u hu
    exact R.arc_circle hu.le
  have hh := ((((R.X_smooth.differentiable (by simp) R.m).hasDerivAt.sub_const R.c).pow 2).const_sub 1).deriv
  change deriv R.circularSq R.m = _ at hh
  rw [he.deriv_eq,hh,R.X_derivative] at h
  have hz : 3*R.m^2-R.A = 0 := sub_self _
  rw [hz] at h
  simp only [mul_zero,neg_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero (R.arc_positive R.turning.le).ne')

theorem turn_cylinder_zero : slope R.cylinder R.m = 0 := by
  have hl : -1 < R.m := by linarith [R.turning]
  have hu : R.m < 1 := by linarith [R.small]
  have h := (radial_speed (R.cylinder_smooth hl hu)).deriv
  have he : (fun t => (1-t^2)*R.cylinder t^2) =ᶠ[𝓝 R.m] fun _ => R.b^2 := by
    filter_upwards [eventually_gt_nhds hl,eventually_lt_nhds hu] with t ht ht'
    exact R.cylinder_sq ht ht'
  rw [he.deriv_eq,deriv_const'] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero (R.cylinder_pos hl hu).ne')

theorem arc_above (hs : 0 ≤ s) (hu : s < 1) (hx : R.X s ≤ 0) :
    R.cylinder s < R.arc s := by
  have h := R.circle_above hs hx
  rw [← R.cylinder_sq (by linarith : -1 < s) hu,← R.arc_circle hs] at h
  exact (sq_lt_sq₀ (R.cylinder_pos (by linarith) hu).le (R.arc_positive hs).le).mp
    (lt_of_mul_lt_mul_left h (by nlinarith))

theorem turn_speed : 0 < slope R.B R.m := by
  have hc := R.cylinder_smooth (by linarith [R.turning] : -1 < R.m)
    (by linarith [R.small] : R.m < 1)
  have hb := R.arc_smooth R.turning.le
  have ht := R.weight_smooth.differentiable (by simp) R.m
  have h := ((hc.differentiableAt (by simp)).hasDerivAt.add
    (ht.hasDerivAt.mul ((hb.differentiableAt (by simp)).hasDerivAt.sub
      (hc.differentiableAt (by simp)).hasDerivAt))).deriv
  change deriv R.half R.m = _ at h
  have he : R.B =ᶠ[𝓝 R.m] R.half := by
    filter_upwards [eventually_gt_nhds R.turning] with t ht
    exact congrArg R.half (abs_of_pos ht)
  have hq : slope R.B R.m = (1-R.m^2) * deriv R.weight R.m * (R.arc R.m - R.cylinder R.m) := by
    have h₁ := R.turn_arc_zero
    have h₂ := R.turn_cylinder_zero
    unfold slope at h₁ h₂ ⊢
    rw [he.deriv_eq,h,he.eq_of_nhds,half]
    simp only [Pi.sub_apply]
    linear_combination R.weight R.m*h₁ + (1-R.weight R.m)*h₂
  rw [hq]
  have hp := R.arc_above R.turning.le (by linarith [R.small])
    (R.X_neg R.turning (by linarith [R.width])).le
  exact mul_pos (mul_pos (by nlinarith [R.turning,R.small]) R.center_slope) (sub_pos.mpr hp)

end Round
end SphereQ.Lobes
