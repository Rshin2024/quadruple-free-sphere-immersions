import LobesArc

/-!
# A cutoff affine at the turn

The blend is constant on each of its outer intervals. On a neighborhood
of m it is affine, with strictly positive derivative. Values to the
left of m are strictly smaller than all values to its right.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Topology
open MarkedRound (step step_smooth step_range)
open WallSwitch (step_zero step_one)
open scoped ContDiff

variable (R : Round) {s t : ℝ}

def line (s : ℝ) := 1/2 + (s-R.m)/(2*R.d)
def lower (s : ℝ) := step (R.m-R.d) (R.m-R.d/2) s
def upper (s : ℝ) := step (R.m+R.d/2) (R.m+R.d) s
def weight (s : ℝ) := (1-R.upper s) * R.lower s * R.line s + R.upper s

theorem weight_smooth : ContDiff ℝ ∞ R.weight := by
  have hl : ContDiff ℝ ∞ R.lower := step_smooth _ _
  have hu : ContDiff ℝ ∞ R.upper := step_smooth _ _
  have hv : ContDiff ℝ ∞ R.line := contDiff_const.add
    ((contDiff_id.sub contDiff_const).div_const _)
  exact (((contDiff_const.sub hu).mul hl).mul hv).add hu

theorem weight_flat (hs : s ≤ R.m-R.d) : R.weight s = 0 := by
  rw [weight,lower,upper,step_zero (by linarith [R.width]) hs,
    step_zero (by linarith [R.width]) (by linarith [R.width])]
  ring

theorem weight_arc (hs : R.m+R.d ≤ s) : R.weight s = 1 := by
  rw [weight,upper,step_one (by linarith [R.width]) hs]
  ring

theorem weight_line (hl : R.m-R.d/2 ≤ s) (hu : s ≤ R.m+R.d/2) :
    R.weight s = R.line s := by
  rw [weight,lower,upper,step_one (by linarith [R.width]) hl,
    step_zero (by linarith [R.width]) hu]
  ring

theorem center_slope : 0 < deriv R.weight R.m := by
  have h : R.weight =ᶠ[𝓝 R.m] R.line := by
    filter_upwards [eventually_gt_nhds (show R.m-R.d/2 < R.m by linarith [R.width]),
      eventually_lt_nhds (show R.m < R.m+R.d/2 by linarith [R.width])] with s ha hb
    exact R.weight_line ha.le hb.le
  have hv : HasDerivAt R.line (1 / (2*R.d)) R.m :=
    (((hasDerivAt_id' R.m).sub_const R.m).div_const (2*R.d)).const_add (1/2)
  rw [h.deriv_eq,hv.deriv]
  exact div_pos one_pos (mul_pos two_pos R.width)

theorem weight_left (hs : s < R.m) : 0 ≤ R.weight s ∧ R.weight s < 1/2 := by
  rcases le_or_gt s (R.m-R.d) with hl|hl
  · rw [R.weight_flat hl]; norm_num
  have he : R.upper s = 0 := step_zero (by linarith [R.width]) (by linarith [R.width])
  have hq : 0 < 2*R.d := mul_pos two_pos R.width
  have hv : 0 < R.line s := by
    have h := (lt_div_iff₀ hq).mpr (show -(1/2 : ℝ)*(2*R.d) < s-R.m by linarith)
    unfold line
    linarith
  have hh : R.line s < 1/2 := by
    unfold line
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hs) hq]
  have hu : R.lower s ∈ Icc (0:ℝ) 1 := step_range _ _ _
  rw [weight,he,sub_zero,one_mul,add_zero]
  exact ⟨mul_nonneg hu.1 hv.le,(mul_le_of_le_one_left hv.le hu.2).trans_lt hh⟩

theorem weight_right (hs : R.m < s) : 1/2 < R.weight s ∧ R.weight s ≤ 1 := by
  rcases le_or_gt (R.m+R.d) s with hu|hu
  · rw [R.weight_arc hu]; norm_num
  have he : R.lower s = 1 := step_one (by linarith [R.width]) (by linarith [R.width])
  have hq : 0 < 2*R.d := mul_pos two_pos R.width
  have hv : R.line s < 1 := by
    have h := (div_lt_iff₀ hq).mpr (show s-R.m < (1/2:ℝ)*(2*R.d) by linarith)
    unfold line
    linarith
  have hh : 1/2 < R.line s := by
    unfold line
    linarith [div_pos (sub_pos.mpr hs) hq]
  have hl : R.upper s ∈ Icc (0:ℝ) 1 := step_range _ _ _
  rw [weight,he,mul_one]
  constructor
  · linarith [mul_nonneg hl.1 (sub_nonneg.mpr hv.le)]
  linarith [mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hv.le)]

theorem weight_bounds (s : ℝ) : 0 ≤ R.weight s ∧ R.weight s ≤ 1 := by
  rcases lt_trichotomy s R.m with h|h|h
  · exact ⟨(R.weight_left h).1,by linarith [(R.weight_left h).2]⟩
  · subst s
    rw [R.weight_line (by linarith [R.width]) (by linarith [R.width])]
    norm_num [line]
  exact ⟨by linarith [(R.weight_right h).1],(R.weight_right h).2⟩

end SphereQ.Lobes.Round
