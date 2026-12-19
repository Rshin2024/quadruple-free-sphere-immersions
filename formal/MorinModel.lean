import MorinRank
import MorinWrap

/-!
# Smoothly closing the ruled cylinder on the ordinary unit sphere

Use h = (16/15) z / (x²+y²). The factor 16/15 gives rational
coordinates for the four exceptional parameters. Cancel the poles in
the formulas first, then prove smoothness on an open neighborhood of
the sphere including both axis points.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin

variable {t : ℝ} {p q r X : Y}

def height (p : Y) := (16/15:ℝ)*p.2.2

def cyl (p : Y) : Y :=
  (p.1 / Real.sqrt (radiusSq p),p.2.1 / Real.sqrt (radiusSq p),height p/radiusSq p)

def quad (p : Y) := radiusSq p ^ 2 + height p ^ 2 + 2*height p*(p.2.1^2-p.1^2)
def weight (p : Y) := radiusSq p^2 + quad p
def radial (p : Y) := Real.sqrt (weight p)
def root (p : Y) := Real.sqrt (radial p)
def denom (p : Y) := radiusSq p * radial p + quad p
def factor (t : ℝ) (p : Y) :=
  Real.exp ((2*p.1*p.2.1+t*radiusSq p)*height p/weight p)
def halfway (t : ℝ) (p : Y) : Y :=
  (factor t p * (2*(radiusSq p-height p)*p.1*root p/denom p),
   factor t p * (2*(radiusSq p+height p)*p.2.1*root p/denom p),
   factor t p * ((radiusSq p*radial p-quad p)/denom p))

theorem axis (h : radiusSq p = 0) : p.1 = 0 ∧ p.2.1 = 0 := by
  unfold radiusSq at h
  exact ⟨by nlinarith [sq_nonneg p.2.1],by nlinarith [sq_nonneg p.1]⟩

theorem cylinder_mem (h : 0 < radiusSq p) : Cylinder (cyl p) := by
  change (p.1 / Real.sqrt (radiusSq p))^2 + (p.2.1 / Real.sqrt (radiusSq p))^2 = 1
  rw [div_pow,div_pow,← add_div,Real.sq_sqrt h.le]
  exact div_self h.ne'

theorem quad_identity (p : Y) :
    radiusSq p * quad p =
      ((radiusSq p-height p)*p.1)^2 + ((radiusSq p+height p)*p.2.1)^2 := by
  unfold quad radiusSq
  ring

theorem quad_axis (h : radiusSq p = 0) : quad p = height p ^ 2 := by
  obtain ⟨hu,hv⟩ := axis h
  simp [quad,h,hu,hv]

theorem quad_nonneg (p : Y) : 0 ≤ quad p := by
  rcases (radius_nonneg p).eq_or_lt with h|h
  · rw [quad_axis h.symm]; positivity
  apply nonneg_of_mul_nonneg_right _ h
  rw [quad_identity]; positivity

theorem axis_height (hp : p ≠ 0) (h : radiusSq p = 0) : height p ≠ 0 := by
  intro he
  obtain ⟨hu,hv⟩ := axis h
  have h0 : p.2.2 = 0 := by unfold height at he;linarith
  exact hp (Prod.ext hu (Prod.ext hv h0))

theorem weight_pos (hp : p ≠ 0) : 0 < weight p := by
  rcases (radius_nonneg p).eq_or_lt with h|h
  · rw [weight,quad_axis h.symm]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (axis_height hp h.symm))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (quad_nonneg p)

theorem radial_pos (hp : p ≠ 0) : 0 < radial p := Real.sqrt_pos.mpr (weight_pos hp)
theorem root_pos (hp : p ≠ 0) : 0 < root p := Real.sqrt_pos.mpr (radial_pos hp)

theorem denom_pos (hp : p ≠ 0) : 0 < denom p := by
  rcases (radius_nonneg p).eq_or_lt with h|h
  · rw [denom,quad_axis h.symm,←h,zero_mul,zero_add]
    exact sq_pos_of_ne_zero (axis_height hp h.symm)
  exact add_pos_of_pos_of_nonneg (mul_pos h (radial_pos hp)) (quad_nonneg p)

theorem height_smooth : ContDiff ℝ ∞ height := contDiff_const.mul contDiff_snd.snd
theorem quad_smooth : ContDiff ℝ ∞ quad := by unfold quad height radiusSq;fun_prop
theorem weight_smooth : ContDiff ℝ ∞ weight := (radius_smooth.pow 2).add quad_smooth

theorem cyl_smooth (hr : 0 < radiusSq p) : ContDiffAt ℝ ∞ cyl p := by
  have h := radius_smooth.contDiffAt.sqrt hr.ne'
  have hs := (Real.sqrt_pos.mpr hr).ne'
  exact (contDiffAt_fst.div h hs).prodMk ((contDiffAt_snd.fst.div h hs).prodMk
    (height_smooth.contDiffAt.div radius_smooth.contDiffAt hr.ne'))

theorem radial_smooth (hp : p ≠ 0) : ContDiffAt ℝ ∞ radial p :=
  weight_smooth.contDiffAt.sqrt (weight_pos hp).ne'

theorem root_smooth (hp : p ≠ 0) : ContDiffAt ℝ ∞ root p :=
  (radial_smooth hp).sqrt (radial_pos hp).ne'

theorem denom_smooth (hp : p ≠ 0) : ContDiffAt ℝ ∞ denom p :=
  (radius_smooth.contDiffAt.mul (radial_smooth hp)).add quad_smooth.contDiffAt

theorem factor_smooth (t : ℝ) (hp : p ≠ 0) : ContDiffAt ℝ ∞ (uncurry factor) (t,p) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Y => (2*z.2.1*z.2.2.1+z.1*radiusSq z.2)*height z.2) := by
    unfold radiusSq height
    fun_prop
  exact ((h.contDiffAt (x:=(t,p))).div ((weight_smooth.comp contDiff_snd).contDiffAt) (weight_pos hp).ne').exp

theorem halfway_smooth (t : ℝ) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry halfway) (t,p) := by
  have h := factor_smooth t hp
  have hD := denom_smooth hp
  have h1 : ContDiffAt ℝ ∞ (fun p => 2*(radiusSq p-height p)*p.1*root p/denom p) p :=
    (((contDiffAt_const.mul ((radius_smooth.sub height_smooth).contDiffAt)).mul
      contDiffAt_fst).mul (root_smooth hp)).div hD (denom_pos hp).ne'
  have h2 : ContDiffAt ℝ ∞ (fun p => 2*(radiusSq p+height p)*p.2.1*root p/denom p) p :=
    (((contDiffAt_const.mul ((radius_smooth.add height_smooth).contDiffAt)).mul
      contDiffAt_snd.fst).mul (root_smooth hp)).div hD (denom_pos hp).ne'
  have h3 : ContDiffAt ℝ ∞ (fun p => (radiusSq p*radial p-quad p)/denom p) p :=
    ((radius_smooth.contDiffAt.mul (radial_smooth hp)).sub quad_smooth.contDiffAt).div hD
      (denom_pos hp).ne'
  exact (h.mul (h1.comp (f:=Prod.snd) _ contDiffAt_snd)).prodMk
    ((h.mul (h2.comp (f:=Prod.snd) _ contDiffAt_snd)).prodMk
      (h.mul (h3.comp (f:=Prod.snd) _ contDiffAt_snd)))

theorem poles (t : ℝ) (hp : p ≠ 0) (hr : radiusSq p = 0) :
    halfway t p = (0,0,-1) := by
  have h : 0 < quad p := by rw [quad_axis hr]; exact sq_pos_of_ne_zero (axis_height hp hr)
  simp [halfway,factor,denom,hr,(axis hr).1,(axis hr).2,neg_div,div_self h.ne']

end SphereQ.Morin
end
