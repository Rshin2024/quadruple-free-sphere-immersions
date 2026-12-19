import LobesNormals

/-!
# Separating the lobes and rounding the comparison sphere

A strictly decreasing replacement of the axial coordinate agrees with
the separated meridian on an equatorial band. The replacement is
embedded and retains full spatial rank as it rounds to a reflected
sphere.
-/

noncomputable section
namespace SphereQ.Lobes
open Filter Topology Set Function
open scoped ContDiff Manifold

def scaleTime (a t : ℝ) := a + Real.smoothTransition t * (5/4-a)

theorem split_path {a : ℝ} (ha : 0 < a) (hu : a < 3/2) :
    Joined univ (lobe a) splitMap := by
  have hs : ContDiff ℝ ∞ (scaleTime a) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have ht : Smooth (fun t => lobe (scaleTime a t)) := by
    apply movie_smooth (A := fun t => axial (scaleTime a t)) (B := fun _ => gain)
    · exact contDiff_snd.mul ((contDiff_snd.pow 2).sub (hs.comp contDiff_fst))
    exact gain_smooth.comp contDiff_snd
  refine ⟨_,⟨ht,fun t => ?_⟩,?_,?_⟩
  · have he := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    apply lobe_good <;> unfold scaleTime <;>
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1),
        mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr h1)]
  · simp [scaleTime,Real.smoothTransition.zero]
  · simp [scaleTime,Real.smoothTransition.one,splitMap]

def mask (z : ℝ) := Real.smoothTransition (2-8*z)
def term (s : ℝ) := s^2 * mask (s^2)
def outerAxis (s : ℝ) := s * (term s - 5/4)
def outerGain (s : ℝ) := term s + 1/2
def roundAxis (t s : ℝ) := (1-Real.smoothTransition t)*outerAxis s - Real.smoothTransition t*s
def roundGain (t s : ℝ) := (1-Real.smoothTransition t)*outerGain s + Real.smoothTransition t
def smoothMap := revolve outerAxis outerGain
def reflected := revolve (fun s => -s) (fun _ => 1)

variable {s t : ℝ} {x y : S}

theorem mask_smooth : ContDiff ℝ ∞ mask :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem term_smooth : ContDiff ℝ ∞ term :=
  (contDiff_id.pow 2).mul (mask_smooth.comp (contDiff_id.pow 2))
theorem outerAxis_smooth : ContDiff ℝ ∞ outerAxis := contDiff_id.mul (term_smooth.sub contDiff_const)
theorem outerGain_smooth : ContDiff ℝ ∞ outerGain := term_smooth.add contDiff_const

theorem mask_off (hs : 1/4 ≤ s) : mask s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem mask_on (hs : s ≤ 1/8) : mask s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem mask_range (s : ℝ) : 0 ≤ mask s ∧ mask s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem mask_deriv (s : ℝ) : deriv mask s ≤ 0 := by
  have hm : Antitone mask := by
    intro u v huv
    exact Real.smoothTransition.monotone (show 2-8*v ≤ 2-8*u by linarith)
  exact hm.deriv_nonpos

theorem term_bounds (s : ℝ) : 0 ≤ term s ∧ term s ≤ 1/4 := by
  refine ⟨mul_nonneg (sq_nonneg _) (mask_range _).1,?_⟩
  rcases le_total (1/4) (s^2) with h|h
  · rw [term,mask_off h,mul_zero]; norm_num
  exact (mul_le_of_le_one_right (sq_nonneg _) (mask_range _).2).trans h

theorem outerGain_pos (s : ℝ) : 0 < outerGain s := by
  unfold outerGain
  linarith [(term_bounds s).1]

theorem outerAxis_speed (s : ℝ) : deriv outerAxis s ≤ -1/2 := by
  have hd : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by
    simpa using hasDerivAt_pow 2 s
  have hm := (mask_smooth.differentiable (by simp) (s^2)).hasDerivAt
  have he := ((hasDerivAt_id' s).mul ((hd.mul (hm.comp (h := fun v : ℝ => v^2) s hd)).sub_const (5/4))).deriv
  change deriv outerAxis s = _ at he
  simp only [Pi.mul_apply,Function.comp_apply] at he
  rw [he]
  have ht := (term_bounds s).2
  unfold term at ht
  linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg s) 2) (mask_deriv (s^2))]

theorem roundAxis_smooth : ContDiff ℝ ∞ (uncurry roundAxis) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub (hs.comp contDiff_fst)).mul
    (outerAxis_smooth.comp contDiff_snd)).sub ((hs.comp contDiff_fst).mul contDiff_snd)

theorem roundGain_smooth : ContDiff ℝ ∞ (uncurry roundGain) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub (hs.comp contDiff_fst)).mul
    (outerGain_smooth.comp contDiff_snd)).add (hs.comp contDiff_fst)

theorem roundGain_pos (t s : ℝ) : 0 < roundGain t s := by
  have h := MarkedProfile.mix_pos
    (show Real.smoothTransition t ∈ Icc (0:ℝ) 1 from
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
        (outerGain_pos s) zero_lt_one
  simpa [MarkedProfile.mix,roundGain] using h

theorem roundAxis_speed (t s : ℝ) : deriv (roundAxis t) s < 0 := by
  let c := Real.smoothTransition t
  have hs := (outerAxis_smooth.differentiable (by simp) s).hasDerivAt
  have he := ((hs.const_mul (1-c)).sub ((hasDerivAt_id' s).const_mul c)).deriv
  change deriv (roundAxis t) s = (1-c)*deriv outerAxis s - c * 1 at he
  rw [he]
  have hc : 0 ≤ c := Real.smoothTransition.nonneg _
  have hl : c ≤ 1 := Real.smoothTransition.le_one _
  linarith [mul_le_mul_of_nonneg_left (outerAxis_speed s) (sub_nonneg.mpr hl)]

theorem round_good (t : ℝ) : Good univ (revolve (roundAxis t) (roundGain t)) := by
  have ha : ContDiff ℝ ∞ (roundAxis t) :=
    roundAxis_smooth.comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id)
  have hb : ContDiff ℝ ∞ (roundGain t) :=
    roundGain_smooth.comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id)
  refine ⟨revolve_imm ha hb (roundGain_pos t) (fun s he =>
    ((roundAxis_speed t s).ne he).elim),free_of_injective ?_,fun _ => mem_univ _⟩
  intro x y he
  exact same_latitude (roundGain_pos t)
    ((strictAnti_of_deriv_neg (roundAxis_speed t)).injective (congrArg Prod.fst he)) he

theorem round_start : revolve (roundAxis 0) (roundGain 0) = smoothMap := by
  funext x
  simp [smoothMap,revolve,profile,roundAxis,roundGain,Real.smoothTransition.zero]

theorem round_end : revolve (roundAxis 1) (roundGain 1) = reflected := by
  funext x
  simp [reflected,revolve,profile,roundAxis,roundGain,Real.smoothTransition.one]

theorem smooth_good : Good univ smoothMap := round_start ▸ round_good 0
theorem split_good : Good univ splitMap := lobe_good (by norm_num) (by norm_num)
theorem round_path : Joined univ smoothMap reflected :=
  ⟨_,⟨movie_smooth roundAxis_smooth roundGain_smooth,round_good⟩,round_start,round_end⟩

theorem band (hx : |lat x| ≤ 1/4) : smoothMap x = splitMap x := by
  have h : lat x ^ 2 ≤ 1/8 := by
    have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr hx
    rw [sq_abs] at hs
    linarith
  have ht : term (lat x) = lat x ^ 2 := by rw [term,mask_on h,mul_one]
  simp only [smoothMap,splitMap,lobe,revolve,Function.comp_apply,profile,outerAxis,outerGain,
    axial,gain]
  unfold lat at ht
  rw [ht]

end SphereQ.Lobes
