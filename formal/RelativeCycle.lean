import RelativeShell

/-!
# The diagonal rotations realizing cyclic assignments

The ambient isotopy turns by ±2π/3 inside radius 3L/8, fades with
the squared distance from the pole, and is stationary outside 5L/12.
Radius preservation gives the inverse, and preservation of the sum
of coordinates fixes the diagonal axial coordinate.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Cycle
open Model (pole_bound)

def axisRotation (c s : ℝ) (x : Pt) : Pt :=
  let m := (x.1+x.2.1+x.2.2)/3
  (m + c*(x.1-m) + s*(x.2.2-x.2.1),
   m + c*(x.2.1-m) + s*(x.1-x.2.2),
   m + c*(x.2.2-m) + s*(x.2.1-x.1))

def sine (θ : ℝ) := Real.sin θ / Real.sqrt 3
def rotate (θ : ℝ) := axisRotation (Real.cos θ) (sine θ)
def axial (x : Pt) := x.1 + x.2.1 + x.2.2

theorem trig (θ : ℝ) : 3 * sine θ ^ 2 + Real.cos θ ^ 2 = 1 := by
  rw [sine,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [Real.sin_sq_add_cos_sq θ]

theorem rotate_radius (θ : ℝ) (x : Pt) : normSq (rotate θ x) = normSq x := by
  simp only [rotate,axisRotation,normSq]
  linear_combination (((x.1-x.2.1)^2+(x.2.1-x.2.2)^2+(x.2.2-x.1)^2)/3) * trig θ

theorem rotate_axial (θ : ℝ) (x : Pt) : axial (rotate θ x) = axial x := by
  simp only [rotate,axisRotation,axial]
  ring

set_option maxHeartbeats 600000 in
theorem rotate_inverse (θ : ℝ) (x : Pt) : rotate (-θ) (rotate θ x) = x := by
  have hs : sine (-θ) = -sine θ := by simp [sine,neg_div]
  rw [rotate,Real.cos_neg,hs,rotate]
  apply Prod.ext
  · simp only [axisRotation]
    linear_combination (x.1 - (x.1+x.2.1+x.2.2)/3) * trig θ
  apply Prod.ext
  · simp only [axisRotation]
    linear_combination (x.2.1 - (x.1+x.2.1+x.2.2)/3) * trig θ
  simp only [axisRotation]
  linear_combination (x.2.2 - (x.1+x.2.1+x.2.2)/3) * trig θ

theorem rotate_zero (x : Pt) : rotate 0 x = x := by
  ext <;> simp [rotate,axisRotation,sine]

theorem rotate_third (x : Pt) : rotate (2*π/3) x = (x.2.2,x.1,x.2.1) := by
  have he : 2*π/3 = π - π/3 := by ring
  have hs : sine (2*π/3) = 1/2 := by
    rw [sine,he,Real.sin_pi_sub,Real.sin_pi_div_three]
    have hn : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  rw [rotate,hs,he,Real.cos_pi_sub,Real.cos_pi_div_three]
  ext <;> simp only [axisRotation] <;> ring

theorem rotate_smooth : ContDiff ℝ ∞ (fun z : ℝ × Pt => rotate z.1 z.2) := by
  unfold rotate axisRotation sine
  fun_prop

def width (L : ℝ) := (5*L/12)^2 - (3*L/8)^2
def fade (L : ℝ) (x : Pt) :=
  clip (((5*L/12)^2 - normSq (x - pole L)) / width L)

def angle (L t : ℝ) (x : Pt) := (2*π/3) * t * fade L x
def move (L t : ℝ) (x : Pt) := pole L + rotate (angle L t x) (x - pole L)

theorem move_zero (L : ℝ) (x : Pt) : move L 0 x = x := by
  simp [move,angle,rotate_zero]

theorem move_radius (L t : ℝ) (x : Pt) :
    normSq (move L t x - pole L) = normSq (x - pole L) := by
  rw [move,add_sub_cancel_left,rotate_radius]

theorem move_axial (L t : ℝ) (x : Pt) :
    axial (move L t x - pole L) = axial (x - pole L) := by
  rw [move,add_sub_cancel_left,rotate_axial]

theorem move_inverse (L t : ℝ) (x : Pt) : move L (-t) (move L t x) = x := by
  have he : angle L (-t) (move L t x) = -angle L t x := by
    rw [angle,fade,move_radius,angle,fade,mul_neg,neg_mul]
  rw [move,he,move,add_sub_cancel_left,rotate_inverse,add_sub_cancel]

theorem move_smooth (L : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × Pt => move L z.1 z.2) := by
  have hh : ContDiff ℝ ∞ (fun x : Pt => normSq (x - pole L)) := by
    unfold normSq; fun_prop
  have hb : ContDiff ℝ ∞ (fade L) :=
    clip_smooth.comp ((contDiff_const.sub hh).div_const _)
  exact contDiff_const.add (rotate_smooth.comp
    (((contDiff_const.mul contDiff_fst).mul (hb.comp contDiff_snd)).prodMk
      (contDiff_snd.sub contDiff_const)))

theorem move_slice (L t : ℝ) : ContDiff ℝ ∞ (move L t) :=
  (move_smooth L).comp (f := fun x => (t,x)) (contDiff_const.prodMk contDiff_id)

theorem move_inj (L t : ℝ) : Injective (move L t) :=
  LeftInverse.injective (g := move L (-t)) (move_inverse L t)

theorem move_rank (L t : ℝ) (x : Pt) : Injective (fderiv ℝ (move L t) x) := by
  have hd := (((move_slice L (-t)).differentiable (by simp) (move L t x)).hasFDerivAt.comp
    x ((move_slice L t).differentiable (by simp) x).hasFDerivAt)
  have he : move L (-t) ∘ move L t = id := funext (move_inverse L t)
  rw [he] at hd
  have hL := hd.unique (hasFDerivAt_id x)
  apply LeftInverse.injective (g := fderiv ℝ (move L (-t)) (move L t x))
  exact fun v => DFunLike.congr_fun hL v

variable {L : ℝ} {x : Pt}

theorem width_pos (hL : 0 < L) : 0 < width L := by
  unfold width
  linarith [sq_pos_of_pos hL]

theorem move_outer (hL : 0 < L) (t : ℝ)
    (hx : (5*L/12)^2 ≤ normSq (x - pole L)) : move L t x = x := by
  have he : fade L x = 0 :=
    clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (width_pos hL).le)
  rw [move,angle,he,mul_zero,rotate_zero,add_sub_cancel]

def perm (x : Pt) : Pt := (x.2.2,x.1,x.2.1)

theorem move_inner (hL : 0 < L) (hx : normSq (x - pole L) ≤ (3*L/8)^2) :
    move L 1 x = perm x := by
  have he : fade L x = 1 := clip_one ((one_le_div (width_pos hL)).mpr
    (sub_le_sub_left hx _))
  rw [move,angle,he,mul_one,mul_one,rotate_third]
  ext <;> simp [pole,perm]

theorem move_germ (hL : 0 < L) (hx : inside L x) : move L 1 =ᶠ[𝓝 x] perm := by
  have hc : Continuous (fun y => normSq (y - pole L)) := by unfold normSq; fun_prop
  have hh : normSq (x - pole L) < (3*L/8)^2 :=
    lt_of_le_of_lt hx (by linarith [sq_pos_of_pos hL])
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hh)] with y hy
  exact move_inner hL hy.le

theorem moved_ball (hL : 0 < L) (t : ℝ) (x : Pt) :
    move L t x ∈ sphereBall (60*L) ↔ x ∈ sphereBall (60*L) := by
  rcases le_total ((5*L/12)^2) (normSq (x - pole L)) with h|h
  · rw [move_outer hL t h]
  have hb : normSq (x - pole L) ≤ (3*L/5)^2 := by linarith [sq_nonneg L]
  exact iff_of_true (pole_bound hL (by rwa [move_radius])) (pole_bound hL hb)

theorem fixed_at_rim (hL : 0 < L) (t : ℝ) (hx : normSq x = (60*L)^2) : move L t x = x := by
  apply move_outer hL
  by_contra! hn
  have hb := pole_bound hL (x := x) (by linarith [sq_nonneg L])
  exact hx.not_lt hb

end SphereQ.Relative.Cycle
end
