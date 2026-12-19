import LobesBlend
import LobesSplit

/-!
# A quadruple-free passage from the round meridian to the polynomial one

Both transverse speeds have the same strict sign at the only two
critical latitudes of the axial projection. A convex interpolation
therefore preserves immersion. Every fibre still has at most three
points because the axial projection is a nonzero multiple of a cubic.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Topology Function
open scoped ContDiff

variable (R : Round) {s t : ℝ}

def stretching (t : ℝ) := (1-Real.smoothTransition t)*R.k + Real.smoothTransition t
def drift (t s : ℝ) := R.stretching t * axial R.A s
def blend (t s : ℝ) :=
  (1-Real.smoothTransition t)*R.B s + Real.smoothTransition t * gain s

theorem stretching_smooth : ContDiff ℝ ∞ R.stretching := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub h).mul contDiff_const).add h

theorem drift_smooth : ContDiff ℝ ∞ (uncurry R.drift) :=
  (R.stretching_smooth.comp contDiff_fst).mul ((axial_smooth R.A).comp contDiff_snd)

theorem blend_smooth : ContDiff ℝ ∞ (uncurry R.blend) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub (h.comp contDiff_fst)).mul (R.B_smooth.comp contDiff_snd)).add
    ((h.comp contDiff_fst).mul (gain_smooth.comp contDiff_snd))

theorem stretching_pos (t : ℝ) : 0 < R.stretching t := by
  have h := MarkedProfile.mix_pos
    (show Real.smoothTransition t ∈ Icc (0:ℝ) 1 from
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) R.positive zero_lt_one
  simpa [stretching,MarkedProfile.mix] using h

theorem blend_pos (t s : ℝ) : 0 < R.blend t s :=
  MarkedProfile.mix_pos (show Real.smoothTransition t ∈ Icc (0:ℝ) 1 from
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
      (R.B_positive s) (gain_pos s)

theorem blend_slope (t s : ℝ) :
    slope (R.blend t) s =
      (1-Real.smoothTransition t) * slope R.B s + Real.smoothTransition t * slope gain s := by
  have hd := ((((R.B_smooth.differentiable (by simp) s).hasDerivAt).const_mul
    (1-Real.smoothTransition t)).add
      (((gain_smooth.differentiable (by simp) s).hasDerivAt).const_mul
        (Real.smoothTransition t))).deriv
  change deriv (R.blend t) s = _ at hd
  unfold slope
  rw [hd]
  unfold blend
  ring

theorem axial_turn {s t : ℝ} (h : deriv (R.drift t) s = 0) :
    s = R.m ∨ s = -R.m := by
  have hd := (((axial_smooth R.A).differentiable (by simp) s).hasDerivAt.const_mul
    (R.stretching t)).deriv
  change deriv (R.drift t) s = _ at hd
  rw [hd] at h
  have he := (mul_eq_zero.mp h).resolve_left (R.stretching_pos t).ne'
  apply R.X_critical
  rw [R.X_derivative,← axial_deriv,he,mul_zero]

theorem polynomial_slope (s : ℝ) : slope gain s = s * (3/2 - 3*s^2) := by
  rw [slope,gain_deriv,gain]
  ring

theorem bend_speed (t : ℝ) : 0 < slope (R.blend t) R.m := by
  have hp : 0 < slope gain R.m := by
    rw [polynomial_slope]
    exact mul_pos R.turning (by nlinarith [R.turning,R.small])
  rw [R.blend_slope]
  exact MarkedProfile.mix_pos (show Real.smoothTransition t ∈ Icc (0:ℝ) 1 from
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) R.turn_speed hp

theorem blend_rank (t : ℝ) : Imm (revolve (R.drift t) (R.blend t)) := by
  have ha : ContDiff ℝ ∞ (R.drift t) :=
    R.drift_smooth.comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id)
  have hb : ContDiff ℝ ∞ (R.blend t) :=
    R.blend_smooth.comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id)
  apply revolve_imm ha hb (R.blend_pos t)
  intro s hs
  change slope (R.blend t) s ≠ 0
  rcases R.axial_turn hs with rfl|rfl
  · exact (R.bend_speed t).ne'
  have he : slope (R.blend t) (-R.m) = -slope (R.blend t) R.m := by
    rw [R.blend_slope,R.blend_slope,R.slope_odd,polynomial_slope,polynomial_slope,neg_sq]
    ring
  rw [he]
  exact neg_ne_zero.mpr (R.bend_speed t).ne'

theorem blend_free (t : ℝ) : Free (revolve (R.drift t) (R.blend t)) := by
  rintro Z p ⟨hp,he⟩
  have hi : Injective (lat ∘ p) := fun i j h =>
    hp (same_latitude (R.blend_pos t) h ((he i).trans (he j).symm))
  have hx (k : Fin 4) : axial R.A (lat (p 0)) = axial R.A (lat (p k)) :=
    mul_left_cancel₀ (R.stretching_pos t).ne' (congrArg Prod.fst ((he 0).trans (he k).symm))
  have h1 := cubic_three (hx 1) (hx 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h2 := cubic_three (hx 1) (hx 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  exact hi.ne (show (2:Fin 4) ≠ 3 by decide) (show lat (p 2) = lat (p 3) by linarith)

theorem interpolate : Joined univ R.surface (lobe R.A) := by
  refine ⟨_,⟨movie_smooth R.drift_smooth R.blend_smooth,fun t =>
    ⟨R.blend_rank t,R.blend_free t,fun _ => mem_univ _⟩⟩,?_,?_⟩
  · funext x
    simp [surface,revolve,profile,drift,stretching,blend,X,Real.smoothTransition.zero]
  · funext x
    simp [lobe,revolve,profile,drift,stretching,blend,Real.smoothTransition.one]

theorem good : Good univ R.surface := by
  obtain ⟨_,h,he,_⟩ := R.interpolate
  exact he ▸ h.good 0

theorem to_split : Joined univ R.surface splitMap :=
  R.interpolate.trans (split_path R.A_pos (by linarith [R.A_small]))

end SphereQ.Lobes.Round
