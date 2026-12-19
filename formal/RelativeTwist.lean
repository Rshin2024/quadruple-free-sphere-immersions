import RelativeLabels

/-!
# A smooth radial half-turn in the empty shell

Rotate about the line through the pole parallel to (1,1,0).
The angle is constant up to radius 2L/5 and vanishes from radius
3L/5 outwards. This leaves a collar at each edge of the shell.
The inverse is obtained by negating the angle. The map will act
on the first two parameter disks only.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Model

def rot (c s : ℝ) (x : Pt) : Pt :=
  ((x.1+x.2.1)/2 + c*((x.1-x.2.1)/2) - s*x.2.2,
   (x.1+x.2.1)/2 - c*((x.1-x.2.1)/2) + s*x.2.2,
   s*(x.1-x.2.1) + c*x.2.2)

def sine (θ : ℝ) := Real.sin θ / Real.sqrt 2
def rotate (θ : ℝ) := rot (Real.cos θ) (sine θ)

theorem trig (θ : ℝ) : 2 * sine θ ^ 2 + Real.cos θ ^ 2 = 1 := by
  rw [sine,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [Real.sin_sq_add_cos_sq θ]

theorem rotate_radius (θ : ℝ) (x : Pt) : normSq (rotate θ x) = normSq x := by
  simp only [rotate,rot,normSq]
  linear_combination ((x.1-x.2.1)^2/2 + x.2.2^2) * trig θ

theorem rotate_fixed (θ : ℝ) (x : Pt) :
    (rotate θ x).1 + (rotate θ x).2.1 = x.1 + x.2.1 := by
  simp only [rotate,rot]
  ring

theorem rotate_inverse (θ : ℝ) (x : Pt) :
    rotate (-θ) (rotate θ x) = x := by
  have hs : sine (-θ) = -sine θ := by simp [sine,neg_div]
  rw [rotate,Real.cos_neg,hs,rotate]
  apply Prod.ext
  · simp only [rot]
    linear_combination ((x.1-x.2.1)/2) * trig θ
  apply Prod.ext
  · simp only [rot]
    linear_combination ((x.2.1-x.1)/2) * trig θ
  simp only [rot]
  linear_combination x.2.2 * trig θ

theorem rotate_zero (x : Pt) : rotate 0 x = x := by
  ext <;> simp [rotate,rot,sine] <;> ring

theorem rotate_pi (x : Pt) : rotate π x = (x.2.1,x.1,-x.2.2) := by
  ext <;> simp [rotate,rot,sine] <;> ring

theorem rotate_smooth : ContDiff ℝ ∞ (fun z : ℝ × Pt => rotate z.1 z.2) := by
  unfold rotate rot sine
  fun_prop

def width (L : ℝ) := (3*L/5)^2 - (2*L/5)^2
def fade (L : ℝ) (x : Pt) :=
  clip (((3*L/5)^2 - normSq (x - pole L)) / width L)

def twist (L θ : ℝ) (x : Pt) := pole L + rotate (θ * fade L x) (x - pole L)
def halfTurn (L : ℝ) (x : Pt) : Pt := (x.2.1,x.1,2*L-x.2.2)

theorem twist_radius (L θ : ℝ) (x : Pt) :
    normSq (twist L θ x - pole L) = normSq (x - pole L) := by
  rw [twist,add_sub_cancel_left,rotate_radius]

theorem twist_fixed (L θ : ℝ) (x : Pt) : (twist L θ x).1 + (twist L θ x).2.1 = x.1 + x.2.1 := by
  have he := rotate_fixed (θ * fade L x) (x - pole L)
  simp only [twist,pole,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at he ⊢
  linarith

theorem twist_inverse (L θ : ℝ) (x : Pt) : twist L (-θ) (twist L θ x) = x := by
  have he : fade L (twist L θ x) = fade L x := by rw [fade,twist_radius,fade]
  rw [twist,he,twist,add_sub_cancel_left,neg_mul,rotate_inverse,add_sub_cancel]

theorem twist_smooth (L : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × Pt => twist L z.1 z.2) := by
  have hh : ContDiff ℝ ∞ (fun x : Pt => normSq (x - pole L)) := by
    unfold normSq; fun_prop
  have hb : ContDiff ℝ ∞ (fade L) :=
    clip_smooth.comp ((contDiff_const.sub hh).div_const _)
  exact contDiff_const.add (rotate_smooth.comp
    ((contDiff_fst.mul (hb.comp contDiff_snd)).prodMk (contDiff_snd.sub contDiff_const)))

theorem twist_slice (L θ : ℝ) : ContDiff ℝ ∞ (twist L θ) :=
  (twist_smooth L).comp (f := fun x => (θ,x)) (contDiff_const.prodMk contDiff_id)

theorem twist_inj (L θ : ℝ) : Injective (twist L θ) :=
  LeftInverse.injective (g := twist L (-θ)) (twist_inverse L θ)

theorem twist_rank (L θ : ℝ) (x : Pt) : Injective (fderiv ℝ (twist L θ) x) := by
  have hd := (((twist_slice L (-θ)).differentiable (by simp) (twist L θ x)).hasFDerivAt.comp
    x ((twist_slice L θ).differentiable (by simp) x).hasFDerivAt)
  have he : twist L (-θ) ∘ twist L θ = id := funext (twist_inverse L θ)
  rw [he] at hd
  have hL := hd.unique (hasFDerivAt_id x)
  apply LeftInverse.injective (g := fderiv ℝ (twist L (-θ)) (twist L θ x))
  exact fun v => DFunLike.congr_fun hL v

variable {L : ℝ} {x : Pt}

theorem width_pos (hL : 0 < L) : 0 < width L := by
  unfold width
  linarith [sq_pos_of_pos hL]

theorem twist_outer (hL : 0 < L) (θ : ℝ)
    (hx : (3*L/5)^2 ≤ normSq (x - pole L)) : twist L θ x = x := by
  have he : fade L x = 0 :=
    clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (width_pos hL).le)
  rw [twist,he,mul_zero,rotate_zero,add_sub_cancel]

theorem twist_inner (hL : 0 < L) (hx : normSq (x - pole L) ≤ (2*L/5)^2) :
    twist L π x = halfTurn L x := by
  have he : fade L x = 1 := clip_one ((one_le_div (width_pos hL)).mpr
    (sub_le_sub_left hx _))
  rw [twist,he,mul_one,rotate_pi]
  ext <;> simp [pole,halfTurn]
  ring

theorem twist_germ (hL : 0 < L) (hx : inside L x) :
    twist L π =ᶠ[𝓝 x] halfTurn L := by
  have hc : Continuous (fun y => normSq (y - pole L)) := by unfold normSq; fun_prop
  have hh : normSq (x - pole L) < (2*L/5)^2 :=
    lt_of_le_of_lt hx (by linarith [sq_pos_of_pos hL])
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hh)] with y hy
  exact twist_inner hL hy.le

theorem twist_origin (hL : 0 < L) (θ : ℝ) : twist L θ =ᶠ[𝓝 (pole 0)] id := by
  have hc : Continuous (fun y => normSq (y - pole L)) := by unfold normSq; fun_prop
  have hh : (3*L/5)^2 < normSq (pole 0 - pole L) := by
    simp [normSq,pole]
    linarith [sq_pos_of_pos hL]
  filter_upwards [(hc.tendsto (pole 0)).eventually (lt_mem_nhds hh)] with y hy
  exact twist_outer hL θ hy.le

theorem pole_bound (hL : 0 < L) (hx : normSq (x - pole L) ≤ (3*L/5)^2) :
    x ∈ sphereBall (60*L) := by
  simp only [normSq,pole,Prod.fst_sub,Prod.snd_sub] at hx
  change x.1^2+x.2.1^2+x.2.2^2 < _
  linarith [sq_nonneg (x.1-2*L),sq_nonneg (x.2.1-2*L),sq_nonneg (x.2.2-2*L),
    sq_pos_of_pos hL]

theorem twist_ball (hL : 0 < L) (θ : ℝ) (x : Pt) :
    twist L θ x ∈ sphereBall (60*L) ↔ x ∈ sphereBall (60*L) := by
  rcases le_total ((3*L/5)^2) (normSq (x - pole L)) with h|h
  · rw [twist_outer hL θ h]
  exact iff_of_true (pole_bound hL (by rwa [twist_radius])) (pole_bound hL h)

end SphereQ.Relative.Model
end
