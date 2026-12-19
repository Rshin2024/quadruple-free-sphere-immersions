import DiskBridge
import BendBridge

/-!
# An explicit smooth round endpoint

The parameter t is the original disk radius, with rim T. Depth D at the
rim, tip radius ρ, tube radius η and the parameter j at the start of the
elbow are independent scales subject to the inequalities in Sizes.

The spherical arc, rear blend, cylinder and integrated quarter-turn use
the same formulas as BendBridge. A smooth change of speed near the pole
makes t the actual transverse radius there. A second such change on the
flat base restores the original radial parameter. Both speed changes
preserve positive velocity in their respective coordinate.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open MarkedProfile MarkedBendBridge
namespace MarkedRound

section Interpolation

variable {a b t : ℝ} {f g : ℝ → ℝ}

def step (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

def interpolate (a b : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := mix (step a b t) (f t) (g t)

theorem step_smooth (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_range (a b t : ℝ) : step a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_monotone (hab : a < b) : Monotone (step a b) := by
  intro s t h
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_nonneg.mpr hab.le))

theorem start (hab : a < b) (ht : t ≤ a) (f g : ℝ → ℝ) : interpolate a b f g t = f t := by
  have h : step a b t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))
  simp [interpolate, h, mix]

theorem finish (hab : a < b) (ht : b ≤ t) (f g : ℝ → ℝ) : interpolate a b f g t = g t := by
  have h : step a b t = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a))
  simp [interpolate, h, mix]

theorem interpolate_smooth (a b : ℝ) (hf : ContDiffAt ℝ ∞ f t)
    (hg : ContDiffAt ℝ ∞ g t) : ContDiffAt ℝ ∞ (interpolate a b f g) t := by
  have hu := (step_smooth a b).contDiffAt (x := t)
  exact ((contDiffAt_const.sub hu).mul hf).add (hu.mul hg)

theorem interpolate_speed (hab : a < b) (hf : ContDiffAt ℝ ∞ f t)
    (hg : ContDiffAt ℝ ∞ g t) (hdf : 0 < deriv f t) (hdg : 0 < deriv g t)
    (hfg : f t ≤ g t) : 0 < deriv (interpolate a b f g) t := by
  have hu := ((step_smooth a b).differentiable (by simp) t).hasDerivAt
  have h₁ := (hf.differentiableAt (by simp)).hasDerivAt
  have h₂ := (hg.differentiableAt (by simp)).hasDerivAt
  have hv := (((hu.const_sub 1).mul h₁).add (hu.mul h₂)).deriv
  have he : deriv (interpolate a b f g) t =
      mix (step a b t) (deriv f t) (deriv g t) + deriv (step a b) t * (g t - f t) := by
    unfold interpolate mix
    convert hv using 1
    · rfl
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (mix_pos (step_range a b t) hdf hdg)
    (mul_nonneg (step_monotone hab).deriv_nonneg (sub_nonneg.mpr hfg))

end Interpolation

/-- Sufficient room for the two reparametrizations and for the stem. -/
structure Sizes (ρ η j D T : ℝ) : Prop where
  pos : 0 < ρ
  width : 0 < η
  thin : η ≤ ρ / 100
  join : 2 * ρ < j
  stem : 3 * ρ + j + η ≤ D
  rim : j + 2 * η < T

variable {ρ η j D T t u : ℝ}

/-- The integral formulas continue to all real arguments, with exactly
vertical and horizontal straight extensions. -/
theorem angle_left (hu : u ≤ 0) : angle u = 0 := by
  simp only [mul_zero, angle, (MarkedBend.Cutoff.admissible.low (2 * u - 1 / 2) (by linarith)).1]

theorem angle_right (hu : 1 ≤ u) : angle u = Real.pi / 2 := by
  simp only [mul_one, angle, (MarkedBend.Cutoff.admissible.high (2 * u - 1 / 2) (by linarith)).1]

theorem beyond_left (η : ℝ) (hu : u ≤ 0) : elbowRadius η u = η := by
  have he : (∫ v in (0 : ℝ)..u, Real.sin (angle v)) = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hu]
    intro v hv
    simp [angle_left hv.2]
  simp [elbowRadius, he]

theorem beyond_right (D η : ℝ) (hu : 1 ≤ u) : elbowStation (D / 20) η u = D := by
  have he : (∫ v in u..1, Real.cos (angle v)) = ∫ _ in u..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hu]
    intro v hv
    simp [angle_right hv.1]
  simp [elbowStation, he]
  ring

def arg (η j t : ℝ) := (t - j) / η

def radial (η j t : ℝ) := elbowRadius η (arg η j t)

def axial (η j D t : ℝ) := elbowStation (D / 20) η (arg η j t)

theorem arg_smooth (η j : ℝ) : ContDiff ℝ ∞ (arg η j) :=
  (contDiff_id.sub contDiff_const).div_const _

theorem radial_smooth (η j : ℝ) : ContDiff ℝ ∞ (radial η j) :=
  (elbow_smooth 0 η).1.comp (arg_smooth η j)

theorem axial_smooth (η j D : ℝ) : ContDiff ℝ ∞ (axial η j D) :=
  (elbow_smooth (D / 20) η).2.comp (arg_smooth η j)

theorem speeds (hη : 0 < η) (j D t : ℝ) :
    deriv (radial η j) t = Real.sin (angle (arg η j t)) ∧
    deriv (axial η j D) t = Real.cos (angle (arg η j t)) := by
  have hu : HasDerivAt (arg η j) (1 / η) t := ((hasDerivAt_id' t).sub_const j).div_const η
  obtain ⟨hR,hw⟩ := elbow_velocity (D / 20) η (arg η j t)
  constructor
  · change deriv (elbowRadius η ∘ arg η j) t = _
    rw [(hR.comp t hu).deriv]
    field_simp
  · change deriv (elbowStation (D / 20) η ∘ arg η j) t = _
    rw [(hw.comp t hu).deriv]
    field_simp

theorem arg_left (hη : 0 < η) (ht : t ≤ j) : arg η j t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hη.le

theorem arg_right (hη : 0 < η) (ht : j + η ≤ t) : 1 ≤ arg η j t :=
  (one_le_div hη).mpr (by linarith)

theorem radial_le (hη : 0 < η) (hj : η ≤ j) (ht : j ≤ t) : radial η j t ≤ t := by
  have hu : 0 ≤ arg η j t := div_nonneg (sub_nonneg.mpr ht) hη.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := arg η j t) (C := 1) (f := fun u => Real.sin (angle u))
    (fun u _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu, one_mul] at h
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hη.le
  rw [arg, mul_div_cancel₀ _ hη.ne'] at h'
  unfold radial elbowRadius arg
  linarith

theorem axial_lower (hη : 0 < η) (hj : 0 ≤ j) (ht : 0 ≤ t) :
    D - η - j ≤ axial η j D t := by
  have hm : Monotone (axial η j D) := by
    apply monotone_of_deriv_nonneg ((axial_smooth η j D).differentiable (by simp))
    intro x
    rw [(speeds hη j D x).2]
    exact (angle_nonneg _).2
  apply le_trans _ (hm ht)
  have hu : 0 ≤ 1 - arg η j 0 := by linarith [arg_left hη hj]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := arg η j 0) (b := 1) (C := 1) (f := fun u => Real.cos (angle u))
    (fun u _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, abs_of_nonneg hu, one_mul] at h
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hη.le
  rw [mul_sub, arg, mul_div_cancel₀ _ hη.ne'] at h'
  unfold axial elbowStation arg
  linarith

/-- Depth rises from the exact northern cap to the long straight segment,
then follows the last coordinate of the prescribed elbow. -/
def depth (ρ η j D : ℝ) : ℝ → ℝ :=
  interpolate (ρ / 3) (ρ / 2) (MarkedGraph.cap ρ) (axial η j D)

/-- This adjustment of radial speed occurs entirely on the flat base. -/
def foot (η j : ℝ) : ℝ → ℝ :=
  interpolate (j + η) (j + 2 * η) (radial η j) id

/-- The two positive-parameter formulas agree on [ρ/2,j]. The negative
extension at zero is signed so that R is smooth across the pole. -/
def radius (ρ η j D t : ℝ) : ℝ :=
  if t ≤ 0 then t else if t ≤ ρ then rearRadius ρ η (depth ρ η j D t - ρ) else foot η j t

def model (ρ η j D : ℝ) : Meridian where
  R := radius ρ η j D
  w := depth ρ η j D

theorem cap_regular (hρ : 0 < ρ) (ht : t ∈ Icc 0 (ρ / 2)) :
    ContDiffAt ℝ ∞ (MarkedGraph.cap ρ) t ∧
    deriv (MarkedGraph.cap ρ) t = t / Real.sqrt (ρ ^ 2 - t ^ 2) := by
  have hr := (sq_lt_sq₀ ht.1 hρ.le).mpr (by linarith [ht.2] : t < ρ)
  have hs : ρ ^ 2 - t ^ 2 ≠ 0 := (sub_pos.mpr hr).ne'
  have h : ContDiffAt ℝ ∞ (fun z : ℝ => ρ ^ 2 - z ^ 2) t :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  refine ⟨contDiffAt_const.sub (h.sqrt hs), ?_⟩
  have hd := (((((hasDerivAt_id' t).pow 2).const_sub (ρ ^ 2)).sqrt hs).const_sub ρ).deriv
  unfold MarkedGraph.cap
  simp only [Pi.pow_apply] at hd
  rw [hd]
  ring

namespace Sizes

variable (h : Sizes ρ η j D T)

include h

theorem jpos : 0 < j := by linarith [h.pos, h.join]

theorem room : ρ / 3 < ρ / 2 ∧ ρ / 2 < j ∧ j + η < j + 2 * η := by
  have hρ := h.pos
  have hη := h.width
  have hj := h.join
  constructor
  · linarith
  constructor <;> linarith

theorem stem_large (ht : 0 ≤ t) : 3 * ρ ≤ axial η j D t :=
  le_trans (by linarith [h.stem]) (axial_lower h.width h.jpos.le ht)

theorem depth_first (ht : t ≤ ρ / 3) : depth ρ η j D t = MarkedGraph.cap ρ t :=
  start h.room.1 ht _ _

theorem depth_late (ht : ρ / 2 ≤ t) : depth ρ η j D t = axial η j D t :=
  finish h.room.1 ht _ _

theorem axial_near (ht : ρ / 2 < t) : depth ρ η j D =ᶠ[𝓝 t] axial η j D := by
  filter_upwards [lt_mem_nhds ht] with x hx using h.depth_late hx.le

theorem depth_smooth (ht : 0 ≤ t) : ContDiffAt ℝ ∞ (depth ρ η j D) t := by
  rcases le_or_gt t (ρ / 2) with ht' | ht'
  · exact interpolate_smooth _ _ (cap_regular h.pos ⟨ht, ht'⟩).1
      (axial_smooth _ _ _).contDiffAt
  · exact (axial_smooth _ _ _).contDiffAt.congr_of_eventuallyEq (h.axial_near ht')

theorem depth_pos (ht : 0 < t) : 0 < depth ρ η j D t := by
  have hau : 0 < axial η j D t := by linarith [h.stem_large ht.le, h.pos]
  rcases le_or_gt t (ρ / 2) with he | he
  · have hcap : 0 < MarkedGraph.cap ρ t := by
      exact sub_pos.mpr ((Real.sqrt_lt' h.pos).mpr (sub_lt_self _ (sq_pos_of_pos ht)))
    exact mix_pos (step_range _ _ _) hcap hau
  · rw [h.depth_late he.le]
    exact hau

theorem depth_speed (ht : 0 < t) (ht' : t ≤ ρ / 2) : 0 < deriv (depth ρ η j D) t := by
  obtain ⟨hs,hd⟩ := cap_regular h.pos ⟨ht.le,ht'⟩
  refine interpolate_speed h.room.1 hs (axial_smooth _ _ _).contDiffAt ?_ ?_ ?_
  · rw [hd]
    exact div_pos ht (Real.sqrt_pos_of_pos (sub_pos.mpr
      ((sq_lt_sq₀ ht.le h.pos.le).mpr (by linarith [h.pos]))))
  · rw [(speeds h.width j D t).2, angle_left (arg_left h.width (ht'.trans h.room.2.1.le)),
      Real.cos_zero]
    exact zero_lt_one
  · unfold MarkedGraph.cap
    linarith [h.stem_large ht.le, h.pos, Real.sqrt_nonneg (ρ ^ 2 - t ^ 2)]

theorem foot_early (ht : t ≤ j + η) : foot η j t = radial η j t :=
  start h.room.2.2 ht _ _

theorem foot_straight (ht : t ≤ j) : foot η j t = η := by
  rw [h.foot_early (by linarith [h.width])]
  exact beyond_left η (arg_left h.width ht)

theorem rear_straight (ht : ρ / 2 ≤ t) : rearRadius ρ η (depth ρ η j D t - ρ) = η := by
  rw [h.depth_late ht]
  apply rear_cylindrical h.pos h.width
  linarith [h.pos, h.stem_large (by linarith [h.pos] : 0 ≤ t),
    (cut_lt_cylinder h.pos h.width).2]

theorem before (ht : 0 < t) (hj : t ≤ j) :
    radius ρ η j D t = rearRadius ρ η (depth ρ η j D t - ρ) := by
  unfold radius
  rw [if_neg ht.not_ge]
  split
  · rfl
  · rename_i ht'
    rw [h.foot_straight hj, h.rear_straight (by linarith [h.pos])]

theorem after (ht : ρ / 2 ≤ t) : radius ρ η j D t = foot η j t := by
  unfold radius
  rw [if_neg (by linarith [h.pos] : ¬ t ≤ 0)]
  split
  · rename_i ht'
    rw [h.rear_straight ht, h.foot_straight (by linarith [h.join,h.pos])]
  · rfl

theorem radius_first (ht : t ≤ ρ / 3) : radius ρ η j D t = t := by
  rcases le_or_gt t 0 with ht' | ht'
  · simp [radius, ht']
  rw [h.before ht' (by linarith [h.join, h.pos]), h.depth_first ht]
  unfold MarkedGraph.cap
  have hr : 0 ≤ ρ ^ 2 - t ^ 2 := sub_nonneg.mpr
    ((sq_le_sq₀ ht'.le h.pos.le).mpr (by linarith [h.pos]))
  have hq : ρ - Real.sqrt (ρ ^ 2 - t ^ 2) - ρ ≤ MarkedTips.cut ρ η := by
    linarith [Real.sqrt_nonneg (ρ ^ 2 - t ^ 2), cut_lower h.pos h.width.le h.thin, h.pos]
  rw [rear_spherical h.pos h.width hq,
    show ρ - Real.sqrt (ρ ^ 2 - t ^ 2) - ρ = -Real.sqrt (ρ ^ 2 - t ^ 2) by ring,
    neg_sq, Real.sq_sqrt hr, sub_sub_cancel, Real.sqrt_sq ht'.le]

theorem radius_near_pole :
    radius ρ η j D =ᶠ[𝓝 0] id := by
  filter_upwards [gt_mem_nhds (by linarith [h.pos] : 0 < ρ / 3)] with x hx
  exact h.radius_first hx.le

theorem foot_near (ht : ρ / 2 < t) : radius ρ η j D =ᶠ[𝓝 t] foot η j := by
  filter_upwards [lt_mem_nhds ht] with x hx using h.after hx.le

theorem radius_smooth (ht : 0 ≤ t) : ContDiffAt ℝ ∞ (radius ρ η j D) t := by
  rcases ht.eq_or_lt with he | ht'
  · subst t
    exact contDiffAt_id.congr_of_eventuallyEq h.radius_near_pole
  rcases lt_or_ge t j with hj | hj
  · have hs := h.depth_smooth ht'.le
    have hr := rear_smooth h.pos h.width (by linarith [h.depth_pos ht'] :
      -ρ < depth ρ η j D t - ρ)
    have hb := hr.comp (f := fun x => depth ρ η j D x - ρ) t (hs.sub contDiffAt_const)
    apply hb.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht', gt_mem_nhds hj] with x hx hx' using h.before hx hx'.le
  · have hf : ContDiffAt ℝ ∞ (foot η j) t :=
      interpolate_smooth _ _ (radial_smooth η j).contDiffAt contDiffAt_id
    exact hf.congr_of_eventuallyEq (h.foot_near (h.room.2.1.trans_le hj))

/-- Once on the base, even the reparametrization has strictly positive
radial speed. Before the base we retain the exact sine and cosine velocities. -/
theorem late_speed (ht : ρ / 2 < t) :
    0 ≤ deriv (radius ρ η j D) t ∧
      Forward (deriv (depth ρ η j D) t) (deriv (radius ρ η j D) t) := by
  rw [(h.axial_near ht).deriv_eq, (h.foot_near ht).deriv_eq, (speeds h.width j D t).2]
  obtain ⟨hs,hc⟩ := angle_nonneg (arg η j t)
  rcases lt_or_ge t (j + η) with he | he
  · have heq : foot η j =ᶠ[𝓝 t] radial η j := by
      filter_upwards [gt_mem_nhds he] with x hx using h.foot_early hx.le
    rw [heq.deriv_eq, (speeds h.width j D t).1]
    refine ⟨hs,hc,?_⟩
    intro hz
    nlinarith only [hs, hz, Real.sin_sq_add_cos_sq (angle (arg η j t))]
  have hv : 0 < deriv (foot η j) t := by
    refine interpolate_speed h.room.2.2 (radial_smooth η j).contDiffAt contDiffAt_id ?_ ?_ ?_
    · rw [(speeds h.width j D t).1, angle_right (arg_right h.width he), Real.sin_pi_div_two]
      exact zero_lt_one
    · rw [deriv_id]
      exact zero_lt_one
    · exact radial_le h.width (by linarith [h.thin,h.join,h.pos]) (by linarith [h.width])
  exact ⟨hv.le,hc,fun _ => hv⟩

theorem speed (ht : 0 ≤ t) :
    Forward (deriv (depth ρ η j D) t) (deriv (radius ρ η j D) t) := by
  rcases ht.eq_or_lt with he | ht'
  · subst t
    have hd : depth ρ η j D =ᶠ[𝓝 0] MarkedGraph.cap ρ := by
      filter_upwards [gt_mem_nhds (by linarith [h.pos] : 0 < ρ / 3)] with x hx
      exact h.depth_first hx.le
    rw [hd.deriv_eq, (cap_regular h.pos ⟨le_rfl,by linarith [h.pos]⟩).2,
      h.radius_near_pole.deriv_eq, deriv_id]
    simp [Forward]
  rcases le_or_gt t (ρ / 2) with hu | hu
  · have hp := h.depth_speed ht' hu
    exact ⟨hp.le, fun he => (hp.ne' he).elim⟩
  · exact (h.late_speed hu).2

theorem flat (ht : j + 2 * η ≤ t) : radius ρ η j D t = t ∧ depth ρ η j D t = D := by
  have ht' : ρ / 2 ≤ t := by linarith [h.room.2.1, h.width]
  rw [h.after ht', h.depth_late ht']
  exact ⟨finish h.room.2.2 ht _ _, beyond_right D η (arg_right h.width (by linarith [h.width]))⟩

/-- The elbow is literally the one from BendBridge on the entire unit interval. -/
theorem elbow (hu : u ∈ Icc (0 : ℝ) 1) :
    (model ρ η j D).R (j + η * u) = elbowRadius η u ∧
    (model ρ η j D).w (j + η * u) = elbowStation (D / 20) η u := by
  have ht : ρ / 2 ≤ j + η * u := by linarith [h.room.2.1,mul_nonneg h.width.le hu.1]
  have ht' : j + η * u ≤ j + η := add_le_add_right (mul_le_of_le_one_right h.width.le hu.2) _
  have he : arg η j (j + η * u) = u := by
    unfold arg
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.width.ne']
  simp only [model, h.after ht, h.foot_early ht', h.depth_late ht, radial, axial, he, and_self]

theorem cylindrical :
    (model ρ η j D).R j = η ∧ D - η ≤ (model ρ η j D).w j := by
  have hx := h.elbow (u := 0) ⟨le_rfl,zero_le_one⟩
  rw [mul_zero, add_zero] at hx
  rw [hx.1, hx.2, beyond_left _ le_rfl]
  have hb := (elbow_bounds (D / 20) h.width.le (t := 0) ⟨le_rfl,zero_le_one⟩).2.2.1
  exact ⟨rfl,by linarith⟩

theorem round : RoundEnd (model ρ η j D) ρ η j T := by
  have hρ := h.pos
  have hη := h.width
  have hj := h.join
  have hT := h.rim
  refine ⟨⟨fun _ ht => h.radius_smooth ht.1, fun _ ht => h.depth_smooth ht.1,
    fun _ ht => h.speed ht.1⟩, ⟨hρ,by linarith⟩, ⟨hη,by linarith⟩, ⟨h.jpos,by linarith⟩,
    ?_, ?_, h.cylindrical.1, fun _ ht => (h.late_speed (h.room.2.1.trans_le ht.1)).1, ?_⟩
  · intro t ht
    have hu : t ≤ ρ / 3 := by linarith [ht.2]
    exact ⟨h.radius_first hu, h.depth_first hu⟩
  · intro t ht
    dsimp only [model]
    rw [h.before ht.1 ht.2.le]
    rcases le_or_gt (cylinder ρ η) (depth ρ η j D t - ρ) with hc | hc
    · exact Or.inl (rear_cylindrical hρ hη hc)
    right
    refine ⟨⟨h.depth_pos ht.1, by linarith [(cut_lt_cylinder hρ hη).2]⟩,
      weight ρ η (depth ρ η j D t - ρ), MarkedBend.Cutoff.admissible.range _, ?_⟩
    rw [rearRadius, show ρ ^ 2 - (depth ρ η j D t - ρ) ^ 2 =
        2 * ρ * depth ρ η j D t - depth ρ η j D t ^ 2 by ring]
    rfl
  · filter_upwards [lt_mem_nhds hT] with t ht
    exact ⟨(h.flat ht.le).1, (h.flat ht.le).2.trans (h.flat hT.le).2.symm⟩

end Sizes

theorem verified (h : Sizes ρ η j D T) :
    RoundEnd (model ρ η j D) ρ η j T ∧ (model ρ η j D).w T = D ∧
      D - η ≤ (model ρ η j D).w j :=
  ⟨h.round, (h.flat h.rim.le).2, h.cylindrical.2⟩

namespace Sizes
variable (h : Sizes ρ η j D T)
include h

/-- Every depth from the pole through the full stem occurs, with the
prescribed radius, on the pre-elbow segment. -/
theorem rear (ht : t ∈ Icc 0 j) :
    (model ρ η j D).R t = rearRadius ρ η ((model ρ η j D).w t - ρ) := by
  rcases ht.1.eq_or_lt with he | ht'
  · subst t
    rw [h.round.profile.radius_zero, h.round.profile.pole, zero_sub,
      rear_spherical h.pos h.width (by linarith [cut_lower h.pos h.width.le h.thin,h.pos]),
      neg_sq, sub_self, Real.sqrt_zero]
  · exact h.before ht' ht.2

theorem reaches {w : ℝ} (hw : w ∈ Icc 0 (D - η)) :
    ∃ t ∈ Icc 0 j, (model ρ η j D).w t = w := by
  have hc : ContinuousOn (model ρ η j D).w (Icc 0 j) :=
    fun _ ht => (h.depth_smooth ht.1).continuousAt.continuousWithinAt
  apply intermediate_value_Icc h.jpos.le hc
  exact ⟨h.round.profile.pole.trans_le hw.1, hw.2.trans h.cylindrical.2⟩

theorem pre_elbow {w Q : ℝ} (hw : w < D - η) :
    (∃ t, 0 ≤ t ∧ w = (MarkedDisks.extend (model ρ η j D) T).w t ∧
      Q = (MarkedDisks.extend (model ρ η j D) T).R t ^ 2) ↔
    0 ≤ w ∧ Q = rearRadius ρ η (w - ρ) ^ 2 := by
  have hj := h.round.join
  constructor
  · rintro ⟨t, ht, hwt, hQ⟩
    have htj : t ≤ j := by
      by_contra! hgt
      have hm := (MarkedDisks.extend_regular h.round.profile t).monotone
        ⟨hj.1.le, hgt.le⟩ ⟨ht,le_rfl⟩ hgt.le
      rw [(MarkedDisks.extend_inside _ hj.2.le).2, ← hwt] at hm
      exact hw.not_ge (h.cylindrical.2.trans hm)
    obtain ⟨hR,hW⟩ := MarkedDisks.extend_inside (model ρ η j D) (htj.trans hj.2.le)
    rw [hwt, hW, hQ, hR, h.rear ⟨ht,htj⟩]
    exact ⟨h.round.profile.depth_nonneg ⟨ht,htj.trans hj.2.le⟩, rfl⟩
  · rintro ⟨hw',rfl⟩
    obtain ⟨t,ht,he⟩ := h.reaches ⟨hw', hw.le⟩
    obtain ⟨hR,hW⟩ := MarkedDisks.extend_inside (model ρ η j D) (ht.2.trans hj.2.le)
    exact ⟨t, ht.1, (hW.trans he).symm, by rw [hR, h.rear ht, he]⟩

end Sizes

variable {L ε : ℝ}

theorem retained_sizes (hL : 0 < L) (hη : η ∈ Ioc 0 (L / 10000)) :
    Sizes (L / 100) η (L / 10) L (2 * (L / 10)) := by
  constructor <;> linarith [hη.1, hη.2]

theorem fourth_sizes (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) :
    Sizes (L / 10000) ε (L / 2) (20 * L + L / 10000) L := by
  constructor <;> linarith [he.1, he.2]

def fourth (L ε : ℝ) := model (L / 10000) ε (L / 2) (20 * L + L / 10000)

theorem fourth_verified (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) :
    RoundEnd (fourth L ε) (L / 10000) ε (L / 2) L ∧
    (fourth L ε).w L = 20 * L + L / 10000 ∧
    19 * L + L / 10000 ≤ (fourth L ε).w (L / 2) := by
  obtain ⟨hr,hw,hj⟩ := verified (fourth_sizes hL he)
  exact ⟨hr, hw, le_trans (by linarith [he.2]) hj⟩

/-- All geometric data needed by the retained-disk extraction, now
constructed from the length scale and three independent widths. -/
def family (hL : 0 < L) {widths : Fin 3 → ℝ}
    (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000)) : MarkedDisks.Family L where
  positive := hL
  ψ := MarkedDisks.standardCut
  cut := MarkedDisks.standardCut_valid
  m i := model (L / 100) (widths i) (L / 10) L
  η := widths
  j _ := L / 10
  round i := (verified (retained_sizes hL (hw i))).1
  height i := (verified (retained_sizes hL (hw i))).2.1

/-! ## Terminal images inside the free ball -/
open MarkedDisks MarkedTips

variable {widths : Fin 3 → ℝ} {x y z : ℝ}

/-- The chart places the first transverse coordinate before the second.
At the middle tip we reverse this order for the cyclic convention used
in the endpoint intersection calculation. -/
def cyclic (i : Fin 3) (a b c : ℝ) : FixedFoot.Point :=
  if i = 1 then place i a c b else place i a b c

def localTip (F : Family L) (i : Fin 3) (x y z : ℝ) : Prop :=
  sqLen x y z ≤ (L / 3) ^ 2 ∧ ∃ p : RetainedDisk L,
    F.patch L 1 i p.val = cyclic i (L + x) (L + y) (L + z)

theorem local_bound (hL : 0 < L) (hs : sqLen x y z ≤ (L / 3) ^ 2) :
    |x| ≤ L / 3 := by
  unfold sqLen at hs
  exact abs_le_of_sq_le_sq (by linarith [sq_nonneg y,sq_nonneg z]) (by linarith)

theorem terminal_range (hL : 0 < L) (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000))
    (i : Fin 3) (hs : sqLen x y z ≤ (L / 3) ^ 2) :
    (∃ p : RetainedDisk L, (family hL hw).patch L 1 i p.val =
      place i (L + x) (L + y) (L + z)) ↔
    0 ≤ -x ∧ y ^ 2 + z ^ 2 = rearRadius (L / 100) (widths i) (-x - L / 100) ^ 2 := by
  have ha := rounding hL (τ := 1) ⟨zero_le_one,le_rfl⟩
  have hx := (abs_le.mp (local_bound hL hs)).1
  have hb : -x < L - widths i := by linarith [(hw i).2]
  have whole :
      place i (L + x) (L + y) (L + z) ∈ range ((family hL hw).patch L 1 i) ↔
      0 ≤ -x ∧ y ^ 2 + z ^ 2 = rearRadius (L / 100) (widths i) (-x - L / 100) ^ 2 := by
    let v : Plane := WithLp.toLp 2 ![y,z]
    have hrel := (family hL hw).relation_iff ha i (-x) v
    rw [plane_norm, show v 0 = y from rfl, show v 1 = z from rfl,sub_neg_eq_add] at hrel
    rw [← hrel, Family.relation, if_neg one_ne_zero]
    simp only [MarkedGraph.rounded,MarkedGraph.mix,sub_self,zero_mul,zero_add,one_mul]
    exact (retained_sizes hL (hw i)).pre_elbow hb
  rw [← whole]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.val,hp⟩
  · rintro ⟨p,hp⟩
    have hi : ‖p‖ ≤ 2 * L := by
      by_contra! hu
      rw [(family hL hw).fixed_boundary ha i hu.le] at hp
      have he : 0 = L + x := by
        fin_cases i <;> simp [original, place] at hp <;> tauto
      linarith
    exact ⟨⟨p,mem_closedBall_zero_iff.mpr hi⟩,hp⟩

theorem localTip_iff (hL : 0 < L) (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000)) (i : Fin 3) :
    localTip (family hL hw) i x y z ↔
      sqLen x y z ≤ (L / 3) ^ 2 ∧ 0 ≤ -x ∧
      y ^ 2 + z ^ 2 = rearRadius (L / 100) (widths i) (-x - L / 100) ^ 2 := by
  unfold localTip cyclic
  refine and_congr_right fun hs => ?_
  split
  · have hs' : sqLen x z y ≤ (L / 3) ^ 2 := by
      rw [show sqLen x z y = sqLen x y z by unfold sqLen; ring]
      exact hs
    rw [terminal_range hL hw i hs', add_comm (z ^ 2) (y ^ 2)]
  · exact terminal_range hL hw i hs

theorem rear_bound (hρ : 0 < ρ) (hη : η ∈ Icc 0 ρ) (q : ℝ) :
    rearRadius ρ η q ^ 2 ≤ ρ ^ 2 := by
  have hw : weight ρ η q ∈ Icc (0 : ℝ) 1 := MarkedBend.Cutoff.admissible.range _
  have hs : Real.sqrt (ρ ^ 2 - q ^ 2) ≤ ρ :=
    Real.sqrt_le_iff.mpr ⟨hρ.le,sub_le_self _ (sq_nonneg _)⟩
  have h0 : 0 ≤ rearRadius ρ η q :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (Real.sqrt_nonneg _))
      (mul_nonneg hw.1 hη.1)
  apply (sq_le_sq₀ h0 hρ.le).mpr
  unfold rearRadius
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hw.2),
    mul_le_mul_of_nonneg_left hη.2 hw.1]

/-- The terminal map itself gives the endpoint hypotheses. In particular
this conclusion applies to the fixed closed disks, including their rims. -/
theorem localTip_good (hL : 0 < L) (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000))
    (i : Fin 3) : TipPatch (L / 100) (localTip (family hL hw) i) := by
  have hρ : 0 < L / 100 := by linarith
  obtain ⟨hη,hη'⟩ := hw i
  constructor
  · intro x y z hx
    have hc := cut_lower hρ hη.le (by linarith : widths i ≤ (L / 100) / 100)
    have hq : -x - L / 100 ≤ cut (L / 100) (widths i) := by linarith
    rw [localTip_iff hL hw i, rear_spherical hρ hη hq]
    have hs (hx' : x ≤ 0) :
        Real.sqrt ((L / 100) ^ 2 - (-x - L / 100) ^ 2) ^ 2 =
        (L / 100) ^ 2 - (-x - L / 100) ^ 2 := by
      apply Real.sq_sqrt
      apply sub_nonneg.mpr
      apply sq_le_sq.mpr
      rw [abs_of_pos hρ, abs_le]
      constructor <;> linarith
    constructor
    · rintro ⟨_,hx',he⟩
      rw [hs (by linarith)] at he
      unfold Tip sqLen
      linarith
    · intro ht
      have hx' := (tip_coordinates hρ ht).2.1
      have hbound := tip_in_double_radius hρ ht
      refine ⟨hbound.trans ((sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)),
        by linarith, ?_⟩
      rw [hs hx']
      unfold Tip sqLen at ht
      linarith
  · intro x y z hf _
    obtain ⟨_,_,he⟩ := (localTip_iff hL hw i).mp hf
    have hh := rear_bound hρ ⟨hη.le,by linarith⟩ (-x - L / 100)
    rw [← he] at hh
    exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg z]) hρ.le,
      abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) hρ.le⟩

theorem eight_with_bubble (hL : 0 < L) (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000))
    {B : Patch} (hB : BubblePatch (L / 10000) B) :
    let F := localTip (family hL hw)
    (tripleLocus (F 0) (F 1) (F 2) B).ncard = 8 :=
  eight_triples (by linarith : 0 < L / 10000) (by linarith : L / 10000 < (L / 100) / 10)
    (localTip_good hL hw 0) (localTip_good hL hw 1) (localTip_good hL hw 2) hB

/-! ## The same meridian on the shortened fourth stem -/
open MarkedBend
open scoped RealInnerProductSpace

variable {s q : ℝ}

theorem shifted_elbow (L ε u : ℝ) :
    elbowStation ((20 * L + L / 10000) / 20) ε u - L / 10000 = elbowStation L ε u := by
  unfold elbowStation
  ring

theorem fourth_elbow {u : ℝ} (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (fourth L ε).R (L / 2 + ε * u) = elbowRadius ε u ∧
    (fourth L ε).w (L / 2 + ε * u) - L / 10000 = elbowStation L ε u := by
  obtain ⟨hr,hw⟩ := (fourth_sizes hL he).elbow hu
  exact ⟨hr,by rw [fourth,hw,shifted_elbow]⟩

theorem elbow_station_large (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000))
    (hu : u ∈ Icc (0 : ℝ) 1) : 23 * L / 8 ≤ elbowStation L ε u := by
  linarith [(elbow_bounds L he.1.le hu).2.2.1, he.2]

/-- In the shortening zone both the old and new radii are the cylindrical
radius. Near the cap the motion is a translation by the moving station. -/
theorem shifted_rear (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hq : -(L / 10000) ≤ q) :
    let z := Shorten.move L s q - Real.sqrt 3 * s
    (-(L / 10000) ≤ z) ∧ rearRadius (L / 10000) ε q = rearRadius (L / 10000) ε z := by
  dsimp only
  rcases le_or_gt q (L / 8) with ht | ht
  · rw [Shorten.move_first hL ht, station, add_sub_cancel_left]
    exact ⟨hq,rfl⟩
  have hm := Shorten.move_strict hL hs ht
  rw [Shorten.move_first hL le_rfl, station] at hm
  have hδ : 0 < L / 10000 := by positivity
  have hc := (cut_lt_cylinder hδ he.1).2
  rw [rear_cylindrical hδ he.1 (by linarith : cylinder (L / 10000) ε ≤ q),
    rear_cylindrical hδ he.1 (by linarith : cylinder (L / 10000) ε ≤
      Shorten.move L s q - Real.sqrt 3 * s)]
  exact ⟨by linarith,rfl⟩

theorem fourth_inner (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 (L / 2)) :
    Section L s ε (Shorten.move L s ((fourth L ε).w t - L / 10000)) ((fourth L ε).R t) := by
  let q := (fourth L ε).w t - L / 10000
  let z := Shorten.move L s q - Real.sqrt 3 * s
  have hδ : 0 < L / 10000 := by positivity
  have hm := (fourth_verified hL he).1
  have ht' : t ∈ Icc 0 L := ⟨ht.1,by linarith [ht.2]⟩
  have hq : -(L / 10000) ≤ q := by
    unfold q
    linarith [hm.profile.depth_nonneg ht']
  obtain ⟨hz,hR⟩ := shifted_rear hL he hs hq
  have hR' : (fourth L ε).R t = rearRadius (L / 10000) ε z :=
    ((fourth_sizes hL he).rear ht).trans hR
  have hstation : Shorten.move L s q = station s z := by
    unfold station z
    ring
  rcases le_or_gt z (cut (L / 10000) ε) with hc | hc
  · refine Section.cap z hstation hc ?_
    have hz' : z ≤ L / 10000 :=
      hc.trans ((cut_lt_cylinder hδ he.1).1.trans (cut_lt_cylinder hδ he.1).2).le
    have hb : z ^ 2 ≤ (L / 10000) ^ 2 := sq_le_sq' hz hz'
    rw [hR', rear_spherical hδ he.1 hc, Real.sq_sqrt (sub_nonneg.mpr hb)]
    ring
  · refine Section.shaft z hstation hc.le ?_ hR'
    have hel := (fourth_elbow hL he (u := 0) ⟨le_rfl,zero_le_one⟩).2
    rw [mul_zero, add_zero] at hel
    have hq' : q ≤ elbowStation L ε 0 := by
      rw [← hel]
      exact sub_le_sub_right (hm.monotone ht' ⟨by linarith, by linarith⟩ ht.2) _
    have hh := (Shorten.move_strict hL hs).monotone hq'
    rw [Shorten.move_last hL (elbow_station_large hL he (u := 0) ⟨le_rfl,zero_le_one⟩)] at hh
    exact hh

theorem fourth_section (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L) :
    Section L s ε (Shorten.move L s ((fourth L ε).w t - L / 10000)) ((fourth L ε).R t) := by
  have hε := he.1
  rcases le_or_gt t (L / 2) with hj | hj
  · exact fourth_inner hL he hs ⟨ht.1,hj⟩
  rcases le_or_gt t (L / 2 + ε) with hu | hu
  · let u := (t - L / 2) / ε
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hj.le) hε.le,
      (div_le_one hε).mpr (by linarith)⟩
    have heq : L / 2 + ε * u = t := by
      unfold u
      rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    obtain ⟨hr,hw⟩ := fourth_elbow hL he hu'
    rw [heq] at hr hw
    rw [hw,Shorten.move_last hL (elbow_station_large hL he hu')]
    exact Section.elbow u hu' rfl hr
  have hm := (fourth_verified hL he).1
  have hr : L / 2 + ε ≤ L := by linarith [ht.2]
  have hl := (fourth_elbow hL he (u := 1) ⟨zero_le_one,le_rfl⟩).2
  rw [mul_one, elbow_last_collar _ _ ⟨by norm_num,le_rfl⟩] at hl
  have hw : (fourth L ε).w t - L / 10000 = 20 * L := by
    have low := hm.monotone ⟨by positivity,hr⟩ ht hu.le
    have high := hm.monotone ht ⟨hL.le,le_rfl⟩ ht.2
    linarith [(fourth_verified hL he).2.1]
  rw [hw, Shorten.move_last hL (by linarith : 23 * L / 8 ≤ 20 * L)]
  refine Section.plane rfl ?_ ?_
  · have hmono : MonotoneOn (fourth L ε).R (Icc (L / 2) L) := by
      have sub : Icc (L / 2) L ⊆ Icc 0 L := Icc_subset_Icc (by positivity) le_rfl
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun u hu => (hm.radius u (sub hu)).continuousAt.continuousWithinAt
      · exact fun u hu => ((hm.radius u (sub (interior_subset hu))).differentiableAt
          (by simp)).differentiableWithinAt
      · exact fun u hu => hm.elbow u (interior_subset hu)
    have hstart := (fourth_elbow hL he (u := 1) ⟨zero_le_one,le_rfl⟩).1
    rw [mul_one] at hstart
    rw [← hstart]
    exact hmono ⟨by linarith,hr⟩ ⟨hj.le,ht.2⟩ hu.le
  · rcases ht.2.lt_or_eq with ht' | ht'
    · exact (hm.bounds ⟨by linarith,ht'⟩).2.le
    · rw [ht',hm.rim.self_of_nhds.1]

/-- A time slice needs an orthonormal normal frame on the centerline.
No regularity of the frame is needed for the image and counting results. -/
abbrev Frame := ℝ → Plane →ₗᵢ[ℝ] E
abbrev FourthDisk (L : ℝ) := ↥(Metric.closedBall (0 : Plane) L)

variable {a : Fin 3 → ℝ} {F : Frame}
def Normal (a : Fin 3 → ℝ) (L : ℝ) (F : Frame) : Prop :=
  ∀ t v, ⟪F t v,deriv (improved a L 1) t⟫ = 0

def position (L s ε : ℝ) (p : Plane) :=
  Shorten.move L s ((fourth L ε).w ‖p‖ - L / 10000)

def offset (F : Frame) (L s ε : ℝ) (p : Plane) :=
  F (position L s ε p) (revolve (fourth L ε) p).1

def fourthMap (a : Fin 3 → ℝ) (F : Frame) (L s ε : ℝ) (p : Plane) :=
  improved a L 1 (position L s ε p) + offset F L s ε p

def xyz (X : E) : FixedFoot.Point := (X 0,X 1,X 2)

def fourthPatch (a : Fin 3 → ℝ) (F : Frame) (L s ε : ℝ) (p : FourthDisk L) :=
  xyz (fourthMap a F L s ε p.val)

theorem actual_section (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (F : Frame) (p : FourthDisk L) :
    Section L s ε (position L s ε p.val) ‖offset F L s ε p.val‖ := by
  have hp := mem_closedBall_zero_iff.mp p.property
  rw [offset, LinearIsometry.norm_map, (fourth_verified hL he).1.profile.image_radius hp]
  exact fourth_section hL he hs ⟨norm_nonneg _,hp⟩

def slice (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hF : Normal a L F) (p : FourthDisk L) : Slice a L 1 s ε :=
  ⟨(position L s ε p.val, offset F L s ε p.val), actual_section hL he hs F p, hF _ _⟩

theorem xyz_injective : Function.Injective xyz := by
  intro X Y he
  obtain ⟨hx,hyz⟩ := Prod.mk.inj he
  obtain ⟨hy,hz⟩ := Prod.mk.inj hyz
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- All three retained patches and the shortened fourth patch now have
both of the properties required by the labeled exclusion theorem. -/
theorem fourth_ok (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hF : Normal a L F) : FourthOK L s ε (fourthPatch a F L s ε) := by
  constructor
  · intro p q hpq
    have h : slice hL he hs hF p = slice hL he hs hF q :=
      slice_injective ha he (r := 1) ⟨zero_le_one,le_rfl⟩ hs (xyz_injective hpq)
    obtain ⟨ht,hn⟩ := Prod.mk.inj (congrArg Subtype.val h)
    change position L s ε p.val = position L s ε q.val at ht
    change offset F L s ε p.val = offset F L s ε q.val at hn
    rw [offset,offset,ht] at hn
    apply Subtype.ext
    apply (fourth_verified hL he).1.profile.disk_injective p.property q.property
    exact Prod.ext ((F _).injective hn)
      (sub_left_inj.mp ((Shorten.move_strict hL hs).injective ht))
  · intro p
    exact slice_fourth ha he hs (slice hL he hs hF p)

theorem four_disks (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000))
    (he : ε ∈ Ioc 0 (L / 1000000)) (hF : Normal a L F) {τ : ℝ} (h : Active L s τ)
    (points : Fin 4 → DiskSource L (FourthDisk L)) (hd : Function.Injective points)
    (X : FixedFoot.Point) :
    ¬ ∀ i, (family hL hw).assembly s τ (fourthPatch a F L s ε) (points i) = X :=
  (family hL hw).assembly_no_four h ⟨he.1.le,he.2⟩ (fourth_ok ha hL he h.height hF)
    points hd X

/-- Every point of the normal plane is represented. This follows just
from the two dimensions of the source and the unit normal. -/
theorem onto_normal {d n : E} (hd : ‖d‖ = 1) (A : Plane →ₗᵢ[ℝ] E)
    (ha : ∀ x, ⟪A x, d⟫ = 0) (hn : ⟪n,d⟫ = 0) : ∃ x, A x = n := by
  let H : Plane × ℝ →ₗ[ℝ] E := {
    toFun := fun p => A p.1 + p.2 • d
    map_add' := by
      intro p q
      simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
      abel
    map_smul' := by
      intro c p
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul, RingHom.id_apply,smul_add,smul_assoc]
  }
  have proj (p : Plane × ℝ) : ⟪H p,d⟫ = p.2 := by
    change ⟪A p.1 + p.2 • d,d⟫ = p.2
    rw [inner_add_left,ha,real_inner_smul_left,real_inner_self_eq_norm_sq,hd]
    ring
  have hi : Function.Injective H := by
    intro p q he
    have hpq : p.2 = q.2 := by rw [← proj p,he,proj]
    change A p.1 + p.2 • d = A q.1 + q.2 • d at he
    rw [hpq] at he
    exact Prod.ext (A.injective (add_right_cancel he)) hpq
  have hdims : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod,Module.finrank_self]
    exact congrArg (· + 1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) |>.trans
      finrank_euclideanSpace_fin.symm
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims).mp hi n
  have hz : p.2 = 0 := by rw [← proj p,hp,hn]
  change A p.1 + p.2 • d = n at hp
  exact ⟨p.1,by simpa [hz] using hp⟩

theorem exit_positive (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (a : Fin 3 → ℝ)
    {n : E} (hq : cut (L / 10000) ε ≤ q) (hn : ‖n‖ ^ 2 ≤ 8 * ε ^ 2)
    (i : Fin 3) : 0 < (q • dir a 1 + n) i := by
  have hδ : 0 < L / 10000 := by positivity
  have hb : (L / 10000) * q ≥ (L / 10000) ^ 2 - 4 * ε ^ 2 := by
    rw [← cut_mul hδ]
    exact mul_le_mul_of_nonneg_left hq hδ.le
  have hv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le n i)
  rw [Real.norm_eq_abs,sq_abs] at hv
  have hp := MarkedClearance.exit_clearance hδ he.1.le (by linarith [he.2]) hb (hv.trans hn)
  rw [PiLp.add_apply,PiLp.smul_apply,dir_end,smul_eq_mul]
  rw [mul_one_div q]
  linarith

theorem sphere_only (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000))
    {X n : E} (hX : ‖X‖ ^ 2 ≤ (L / 3) ^ 2) (ho : ∃ i, X i ≤ 0)
    (hm : Section L L ε t ‖n‖) (hn : ⟪n,deriv (improved a L 1) t⟫ = 0)
    (hx : improved a L 1 t + n = originAt L + X) :
    ‖X‖ ^ 2 = (L / 10000) ^ 2 := by
  have ht : t < 4 * L := by
    have hr := (Section.limits he ⟨hL.le,le_rfl⟩ hm).2.2.1
    have hsub := norm_sub_le (improved a L 1 t + n) n
    rw [add_sub_cancel_right,EntireStem.raynorm ha,hx] at hsub
    have hsum := norm_add_le (originAt L) X
    rw [origin_norm hL.le] at hsum
    linarith [station_bound hL le_rfl,le_abs_self t,le_of_sq_le_sq hX (by positivity)]
  cases hm with
  | cap q ht' _ hR =>
    subst t
    have hgeo := (inner_geometry ha hL (Or.inr rfl) ht hn).1
    rw [hx,add_sub_cancel_left] at hgeo
    exact hgeo.trans hR
  | shaft q ht' hq _ hR =>
    subst t
    rw [inner_center a hL (Or.inr rfl) ht.le,add_assoc] at hx
    have hX' := add_left_cancel hx
    obtain ⟨i,hi⟩ := ho
    have hh := (rear_bounds (show 0 < L / 10000 by positivity) he.1.le hq).2
    rw [← hR] at hh
    exact ((exit_positive hL he a hq hh i).not_ge (hX'.symm ▸ hi)).elim
  | elbow u hu ht' _ =>
    linarith [(elbow_bounds L he.1.le hu).2.2.1,he.2]
  | plane ht' _ _ => linarith

theorem sphere_cut (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000))
    {X : E} (hX : ‖X‖ ^ 2 = (L / 10000) ^ 2) (ho : ∃ i, X i ≤ 0) :
    let z := ⟪X,dir a 1⟫
    let n := X - z • dir a 1
    z ∈ Icc (-(L / 10000)) (cut (L / 10000) ε) ∧
      ⟪n,dir a 1⟫ = 0 ∧ ‖n‖ ^ 2 = (L / 10000) ^ 2 - z ^ 2 := by
  let z := ⟪X,dir a 1⟫
  let n := X - z • dir a 1
  have hδ : 0 < L / 10000 := by positivity
  have hz : ⟪n,dir a 1⟫ = 0 := by
    rw [show n = _ from rfl, inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,dir_unit ha]
    unfold z
    ring
  have hn : ‖n‖ ^ 2 = (L / 10000) ^ 2 - z ^ 2 := by
    unfold n z
    rw [norm_sub_sq_real,hX,real_inner_smul_right,norm_smul,dir_unit ha,mul_one,
      Real.norm_eq_abs,sq_abs]
    ring
  have hb := abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖n‖] :
    z ^ 2 ≤ (L / 10000) ^ 2) hδ.le
  refine ⟨⟨(abs_le.mp hb).1,?_⟩,hz,hn⟩
  change z ≤ _
  by_contra! hq
  have hc := mul_le_mul_of_nonneg_left hq.le hδ.le
  rw [cut_mul hδ] at hc
  have ht : ‖n‖ ^ 2 ≤ 8 * ε ^ 2 := by
    nlinarith only [hn,hc,sq_nonneg (L / 10000 - z)]
  obtain ⟨i,hi⟩ := ho
  have hp := exit_positive hL he a hq.le ht i
  unfold n at hp
  rw [add_sub_cancel] at hp
  exact hp.not_ge hi

/-- Reverse incidence. A point of the bubble with at least one nonpositive
coordinate relative to the pole survives the trim, and has a preimage on
the parametrized fourth source disk. -/
theorem sphere_covered (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hF : Normal a L F)
    {X : E} (hX : ‖X‖ ^ 2 = (L / 10000) ^ 2) (ho : ∃ i, X i ≤ 0) :
    ∃ p : FourthDisk L, fourthMap a F L L ε p.val = originAt L + X := by
  let z := ⟪X,dir a 1⟫
  let n := X - z • dir a 1
  have hδ : 0 < L / 10000 := by positivity
  have hc : cut (L / 10000) ε < L / 10000 :=
    (cut_lt_cylinder hδ he.1).1.trans (cut_lt_cylinder hδ he.1).2
  have hcut : z ∈ Icc (-(L / 10000)) (cut (L / 10000) ε) ∧
      ⟪n,dir a 1⟫ = 0 ∧ ‖n‖ ^ 2 = (L / 10000) ^ 2 - z ^ 2 :=
    sphere_cut ha hL he hX ho
  obtain ⟨hz,hn,hn'⟩ := hcut
  have ht : station L z < 4 * L := by
    unfold station
    linarith [station_bound hL le_rfl,hz.2]
  have hperp (v : Plane) : ⟪F (station L z) v,dir a 1⟫ = 0 := by
    rw [← inner_tangent a hL ht]
    exact hF _ _
  obtain ⟨v,hv⟩ := onto_normal (dir_unit ha 1) (F (station L z)) hperp hn
  have hb : z + L / 10000 ∈ Icc 0 (20 * L + L / 10000 - ε) :=
    ⟨by linarith [hz.1],by linarith [hz.2,he.2]⟩
  have hs := fourth_sizes hL he
  obtain ⟨t,ht',hw⟩ := hs.reaches hb
  have hr : ‖v‖ ^ 2 = (fourth L ε).R t ^ 2 := by
    rw [fourth,hs.rear ht',hw,add_sub_cancel_right,rear_spherical hδ he.1 hz.2,
      Real.sq_sqrt (by linarith [sq_nonneg ‖n‖]),← hn',← hv,LinearIsometry.norm_map]
  have hm := (fourth_verified hL he).1
  have hb' : t ∈ Icc 0 L := ⟨ht'.1,by linarith [ht'.2]⟩
  obtain ⟨p,hp,hp'⟩ := revolve_surjective_fiber hm.profile hb' v hr
  have hpos : position L L ε p = station L z := by
    rw [position,hp, show (fourth L ε).w t = _ from hw,add_sub_cancel_right]
    exact Shorten.move_first hL (by linarith [hz.2]) L
  refine ⟨⟨p,mem_closedBall_zero_iff.mpr (hp.trans_le hb'.2)⟩,?_⟩
  change fourthMap a F L L ε p = _
  rw [fourthMap,offset,hpos,hp',inner_center a hL (Or.inr rfl) ht.le]
  dsimp only
  rw [hv,add_assoc]
  unfold n
  rw [add_sub_cancel]

def vector (x y z : ℝ) : E := WithLp.toLp 2 ![x,y,z]

theorem vector_sq (x y z : ℝ) : ‖vector x y z‖ ^ 2 = sqLen x y z := by
  rw [← point_normSq]
  rfl

def localBubble (a : Fin 3 → ℝ) (F : Frame) (L ε x y z : ℝ) : Prop :=
  sqLen x y z ≤ (L / 3) ^ 2 ∧
    ∃ p : FourthDisk L, fourthMap a F L L ε p.val = originAt L + vector x y z

theorem localBubble_good (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (he : ε ∈ Ioc 0 (L / 1000000)) (hF : Normal a L F) :
    BubblePatch (L / 10000) (localBubble a F L ε) := by
  intro x y z ho
  have hi : ∃ i, vector x y z i ≤ 0 := by
    rcases ho with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  unfold localBubble Bubble
  rw [← vector_sq]
  constructor
  · rintro ⟨hs,p,hp⟩
    exact sphere_only ha hL he hs hi (actual_section hL he ⟨hL.le,le_rfl⟩ F p) (hF _ _) hp
  · intro hX
    exact ⟨hX.trans_le ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)),
      sphere_covered ha hL he hF hX hi⟩

/-- The eight distinct spatial triple points of this particular endpoint,
counted inside the free ball on the actual four closed source disks. -/
theorem eight_on_disks (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000)) (he : ε ∈ Ioc 0 (L / 1000000))
    (hF : Normal a L F) :
    let G := localTip (family hL hw)
    (tripleLocus (G 0) (G 1) (G 2) (localBubble a F L ε)).ncard = 8 :=
  eight_with_bubble hL hw (localBubble_good ha hL he hF)

/-! ## From labeled loci to actual triples of preimages -/
section CountPreimages

variable {A : Type*}

def ThreeAt (f : A → FixedFoot.Point) (X : FixedFoot.Point) : Prop :=
  ∃ p : Fin 3 → A, Function.Injective p ∧ ∀ i, f (p i) = X

def hits (ℓ : A → Fin 4) (f : A → FixedFoot.Point) (X : FixedFoot.Point) (i : Fin 4) : Prop :=
  ∃ a, ℓ a = i ∧ f a = X

def threeOfFour (P : Fin 4 → Prop) : Prop :=
  ((P 0 ∧ P 1 ∧ P 2) ∨ (P 0 ∧ P 1 ∧ P 3)) ∨
    ((P 1 ∧ P 2 ∧ P 3) ∨ (P 2 ∧ P 0 ∧ P 3))

private theorem pair_met :
    ∀ a b c i j : Fin 4, a ≠ b → a ≠ c → b ≠ c → i ≠ j →
      (a = i ∨ b = i ∨ c = i) ∨ (a = j ∨ b = j ∨ c = j) := by
  decide

private theorem three_hit {P : Fin 4 → Prop} (h : ∀ i j, i ≠ j → P i ∨ P j) :
    threeOfFour P := by
  by_cases ha : P 0
  · by_cases hb : P 1
    · rcases h 2 3 (by decide) with hc | hd
      · exact .inl (.inl ⟨ha,hb,hc⟩)
      · exact .inl (.inr ⟨ha,hb,hd⟩)
    · exact .inr (.inr ⟨(h 1 2 (by decide)).resolve_left hb,ha,
        (h 1 3 (by decide)).resolve_left hb⟩)
  · exact .inr (.inl ⟨(h 0 1 (by decide)).resolve_left ha,
      (h 0 2 (by decide)).resolve_left ha,(h 0 3 (by decide)).resolve_left ha⟩)

private theorem realize_three {ℓ : A → Fin 4} {f : A → FixedFoot.Point} {X : FixedFoot.Point}
    {i j k : Fin 4} (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (H : hits ℓ f X i ∧ hits ℓ f X j ∧ hits ℓ f X k) : ThreeAt f X := by
  obtain ⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩,⟨c,rfl,hc⟩⟩ := H
  have hab : a ≠ b := fun he => hi (congrArg ℓ he)
  have hac : a ≠ c := fun he => hj (congrArg ℓ he)
  have hbc : b ≠ c := fun he => hk (congrArg ℓ he)
  refine ⟨![a,b,c], ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  · intro u
    fin_cases u
    · exact ha
    · exact hb
    · exact hc

theorem three_iff (ℓ : A → Fin 4) (f : A → FixedFoot.Point) (X : FixedFoot.Point)
    (hinj : ∀ a b, ℓ a = ℓ b → f a = f b → a = b) :
    ThreeAt f X ↔ threeOfFour (hits ℓ f X) := by
  constructor
  · rintro ⟨p,hp,hf⟩
    have hin : Function.Injective (ℓ ∘ p) := fun i j he =>
      hp (hinj _ _ he ((hf i).trans (hf j).symm))
    apply three_hit
    intro i j hij
    have hh (k : Fin 4) (h : ℓ (p 0) = k ∨ ℓ (p 1) = k ∨ ℓ (p 2) = k) : hits ℓ f X k := by
      rcases h with he | he | he
      · exact ⟨p 0,he,hf _⟩
      · exact ⟨p 1,he,hf _⟩
      · exact ⟨p 2,he,hf _⟩
    exact (pair_met (ℓ (p 0)) (ℓ (p 1)) (ℓ (p 2)) i j
      (hin.ne (by decide)) (hin.ne (by decide)) (hin.ne (by decide)) hij).imp (hh i) (hh j)
  · rintro ((h|h)|(h|h)) <;> exact realize_three (by decide) (by decide) (by decide) h

def terminalLocus (G : Family L) (g : A → FixedFoot.Point) : Set FixedFoot.Point :=
  {X | normSq (X - pole L) ≤ (L / 3) ^ 2 ∧ ThreeAt (G.assembly L 1 g) X}

def diskLabel : DiskSource L A → Fin 4 := label ∘ includeDisk

theorem hit_retained (G : Family L) (g : A → FixedFoot.Point) (X : FixedFoot.Point) (i : Fin 3) :
    hits diskLabel (G.assembly L 1 g) X i.castSucc ↔
      ∃ p : RetainedDisk L, G.patch L 1 i p.val = X := by
  constructor
  · rintro ⟨⟨k,p⟩|p,hk,hx⟩
    · have he := Fin.castSucc_injective 3 (show k.castSucc = i.castSucc from hk)
      subst k
      exact ⟨p,hx⟩
    · exact (Fin.castSucc_ne_last i hk.symm).elim
  · rintro ⟨p,hp⟩
    exact ⟨.inl (i,p),rfl,hp⟩

theorem hit_added (G : Family L) (g : A → FixedFoot.Point) (X : FixedFoot.Point) :
    hits diskLabel (G.assembly L 1 g) X 3 ↔ ∃ p, g p = X := by
  constructor
  · rintro ⟨⟨i,p⟩|p,hi,hx⟩
    · exact (Fin.castSucc_ne_last i hi).elim
    · exact ⟨p,hx⟩
  · rintro ⟨p,hp⟩
    exact ⟨.inr p,rfl,hp⟩

end CountPreimages

private theorem restrict_three (B : Prop) (P : Fin 4 → Prop) :
    threeOfFour (fun i => B ∧ P i) ↔ B ∧ threeOfFour P := by
  unfold threeOfFour
  tauto

/-- Mark-relative coordinates in the analytic count are translated to
the true spatial coordinates of the assembled source map. -/
theorem translate_locus (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L / 1000000)) (hF : Normal a L F)
    (G : Family L) (X : FixedFoot.Point) :
    X ∈ tripleLocus (localTip G 0) (localTip G 1) (localTip G 2) (localBubble a F L ε) ↔
    pole L + X ∈ terminalLocus G (fourthPatch a F L L ε) := by
  obtain ⟨x,y,z⟩ := X
  let g := fourthPatch a F L L ε
  let Y := pole L + (x,y,z)
  let B := sqLen x y z ≤ (L / 3) ^ 2
  let H := hits diskLabel (G.assembly L 1 g) Y
  have h0 : localTip G 0 x y z ↔ B ∧ H 0 :=
    and_congr_right (fun _ => (hit_retained G g Y 0).symm)
  have h1 : localTip G 1 y z x ↔ B ∧ H 1 := by
    unfold localTip
    rw [show sqLen y z x = sqLen x y z by unfold sqLen; ring]
    exact and_congr_right (fun _ => (hit_retained G g Y 1).symm)
  have h2 : localTip G 2 z x y ↔ B ∧ H 2 := by
    unfold localTip
    rw [show sqLen z x y = sqLen x y z by unfold sqLen; ring]
    exact and_congr_right (fun _ => (hit_retained G g Y 2).symm)
  have h3 : localBubble a F L ε x y z ↔ B ∧ H 3 := by
    apply and_congr_right
    intro _
    unfold H
    rw [hit_added]
    exact exists_congr fun _ => xyz_injective.eq_iff.symm
  have hi : ∀ p q, diskLabel p = diskLabel q →
      G.assembly L 1 g p = G.assembly L 1 g q → p = q := by
    intro p q hl hab
    exact include_injective (G.same_sheet (rounding hL ⟨zero_le_one,le_rfl⟩)
      (fourth_ok ha hL he ⟨hL.le,le_rfl⟩ hF).injective _ _ hl hab)
  have hterm : Y ∈ terminalLocus G g ↔ B ∧ threeOfFour H := by
    unfold terminalLocus
    rw [Set.mem_ofPred_eq, three_iff diskLabel _ Y hi]
    unfold Y
    rw [add_sub_cancel_left]
    rfl
  rw [hterm,← restrict_three]
  simp only [tripleLocus,triples123,triples124,triples234,triples314,
    Set.mem_union, Set.mem_ofPred_eq, h0,h1,h2,h3]
  rfl

/-- Exactly eight points in the closed free ball have three distinct
preimages on the explicit union. The four-disk theorem excludes a fourth. -/
theorem eight_preimages (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hw : ∀ i, widths i ∈ Ioc 0 (L / 10000)) (he : ε ∈ Ioc 0 (L / 1000000))
    (hF : Normal a L F) :
    (terminalLocus (family hL hw) (fourthPatch a F L L ε)).ncard = 8 := by
  have hcount := eight_on_disks ha hL hw he hF
  dsimp only at hcount
  rw [← hcount]
  symm
  refine Set.ncard_congr (fun p _ => pole L + p)
    (fun p hp => (translate_locus ha hL he hF _ p).mp hp)
    (fun _ _ _ _ heq => add_left_cancel heq) ?_
  intro q hq
  have hh : pole L + (q - pole L) = q := add_sub_cancel _ _
  exact ⟨q - pole L,(translate_locus ha hL he hF _ _).mpr (hh.symm ▸ hq),hh⟩

end MarkedRound
end

#print axioms MarkedRound.verified
#print axioms MarkedRound.Sizes.elbow
#print axioms MarkedRound.fourth_verified
#print axioms MarkedRound.localTip_iff
#print axioms MarkedRound.localBubble_good
#print axioms MarkedRound.fourth_section
#print axioms MarkedRound.four_disks
#print axioms MarkedRound.eight_preimages
