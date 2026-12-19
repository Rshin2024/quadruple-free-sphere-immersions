import LobesTurns
import LobesInterpolate

/-!
# Moving arbitrary axial critical latitudes

A cubic with the chosen critical points and an exponential radius
factor give canonical models for the open triangle −1 < l < r < 1.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function
open scoped ContDiff

def cubic (l r s : ℝ) := s^3 - (3/2)*(l+r)*s^2 + 3*l*r*s
def intensity (l r : ℝ) := 2/((1-l^2)*(1-r^2)*(r-l))
def bulge (l r s : ℝ) := Real.exp (intensity l r * (s-(l+r)/2)^2)

variable {l r s : ℝ}

theorem cubic_velocity (l r s : ℝ) : deriv (cubic l r) s = 3*(s-l)*(s-r) := by
  have he := ((((hasDerivAt_pow 3 s).sub ((hasDerivAt_pow 2 s).const_mul
    ((3/2)*(l+r)))).add ((hasDerivAt_id' s).const_mul (3*l*r)))).deriv
  change deriv (cubic l r) s = _ at he
  rw [he]
  simp
  ring

theorem bulge_velocity (l r s : ℝ) :
    deriv (bulge l r) s = bulge l r s * (intensity l r * (2*s-l-r)) := by
  have h := (((((hasDerivAt_id' s).sub_const ((l+r)/2)).pow 2).const_mul
    (intensity l r)).exp).deriv
  change deriv (bulge l r) s = _ at h
  rw [h]
  simp only [bulge,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

theorem ValidTurns.bounds (h : ValidTurns l r) :
    0 < 1-l^2 ∧ 0 < 1-r^2 ∧ 0 < r-l := by
  obtain ⟨hl,hm,hr⟩ := h
  exact ⟨by nlinarith [hm.trans hr],by nlinarith [hl.trans hm],by linarith⟩

theorem intensity_bound (h : ValidTurns l r) :
    1 < (1-l^2)*intensity l r*(r-l) ∧ 1 < (1-r^2)*intensity l r*(r-l) := by
  obtain ⟨ha,hb,hc⟩ := h.bounds
  constructor
  · have he : (1-l^2)*intensity l r*(r-l) = 2/(1-r^2) := by unfold intensity; field_simp
    rw [he,lt_div_iff₀ hb]
    nlinarith [sq_nonneg r]
  · have he : (1-r^2)*intensity l r*(r-l) = 2/(1-l^2) := by unfold intensity; field_simp
    rw [he,lt_div_iff₀ ha]
    nlinarith [sq_nonneg l]

theorem standard_turns (h : ValidTurns l r) : TwoTurns (cubic l r) (bulge l r) l r := by
  refine ⟨h,by unfold cubic; fun_prop,by unfold bulge; fun_prop,fun _ _ => Real.exp_pos _,?_,?_,?_,?_,?_⟩
  · intro s hs
    rw [cubic_velocity,mul_assoc]
    exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg (sub_neg.mpr hs.2)
      (sub_neg.mpr (hs.2.trans h.2.1)))
  · intro s hs
    rw [cubic_velocity]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hs.1)) (sub_neg.mpr hs.2)
  · intro s hs
    rw [cubic_velocity]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (h.2.1.trans hs.1))) (sub_pos.mpr hs.1)
  · rw [slope,bulge_velocity]
    have he : 0 < bulge l r l := Real.exp_pos _
    have hs : 0 < (1-l^2)*intensity l r*(r-l)+l := by linarith [(intensity_bound h).1,h.1]
    linarith only [mul_pos he hs]
  · rw [slope,bulge_velocity]
    have he : 0 < bulge l r r := Real.exp_pos _
    have hs : 0 < (1-r^2)*intensity l r*(r-l)-r := by linarith [(intensity_bound h).2,h.2.2]
    linarith only [mul_pos he hs]
theorem turns_join {a b : ℝ} (h : ValidTurns l r) (h' : ValidTurns a b) :
    Joined univ (revolve (cubic l r) (bulge l r)) (revolve (cubic a b) (bulge a b)) := by
  let L : ℝ → ℝ := fun t => l + Real.smoothTransition t*(a-l)
  let R : ℝ → ℝ := fun t => r + Real.smoothTransition t*(b-r)
  have H (t) : ValidTurns (L t) (R t) := by
    have ht : Real.smoothTransition t ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨h4,h5,h6⟩ := h'
    have hl := MarkedProfile.mix_pos ht (sub_pos.mpr h1) (sub_pos.mpr h4)
    have hm := MarkedProfile.mix_pos ht (sub_pos.mpr h2) (sub_pos.mpr h5)
    have hr := MarkedProfile.mix_pos ht (sub_pos.mpr h3) (sub_pos.mpr h6)
    unfold MarkedProfile.mix at hl hm hr
    unfold ValidTurns L R
    exact ⟨by linarith,by linarith,by linarith⟩
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hl : ContDiff ℝ ∞ L := contDiff_const.add (hs.mul contDiff_const)
  have hr : ContDiff ℝ ∞ R := contDiff_const.add (hs.mul contDiff_const)
  have hi : ContDiff ℝ ∞ (fun t => intensity (L t) (R t)) := by
    unfold intensity
    apply ContDiff.div contDiff_const _ _
    · fun_prop
    intro t
    obtain ⟨ha,hb,hc⟩ := (H t).bounds
    exact (mul_pos (mul_pos ha hb) hc).ne'
  have hm : Smooth (fun t => revolve (cubic (L t) (R t)) (bulge (L t) (R t))) := by
    apply movie_smooth
    · unfold uncurry cubic
      fun_prop
    · have hu : ContDiff ℝ ∞ (fun z : ℝ × ℝ => intensity (L z.1) (R z.1)) :=
        hi.comp contDiff_fst
      unfold uncurry bulge
      exact (hu.mul ((contDiff_snd.sub (((hl.comp contDiff_fst).add
        (hr.comp contDiff_fst)).div_const _)).pow 2)).exp
  exact ⟨_,⟨hm,fun t => (standard_turns (H t)).good⟩,
    by simp [L,R,Real.smoothTransition.zero],by simp [L,R,Real.smoothTransition.one]⟩

theorem standard_polynomial : TwoTurns (axial (1/3)) gain (-1/3) (1/3) := by
  refine ⟨by norm_num [ValidTurns],axial_smooth _,gain_smooth,fun _ _ => gain_pos _,?_,?_,?_,?_,?_⟩
  · intro s hs; rw [axial_deriv]; nlinarith [hs.2]
  · intro s hs; rw [axial_deriv]; nlinarith [hs.1,hs.2]
  · intro s hs; rw [axial_deriv]; nlinarith [hs.1]
  · rw [Round.polynomial_slope]; norm_num
  · rw [Round.polynomial_slope]; norm_num

theorem TwoTurns.to_polynomial {A B : ℝ → ℝ} (h : TwoTurns A B l r) :
    Joined univ (revolve A B) (lobe (1/3)) :=
  (h.join (standard_turns h.order)).trans
    ((turns_join h.order standard_polynomial.order).trans
      ((standard_turns standard_polynomial.order).join standard_polynomial))

end SphereQ.Lobes
