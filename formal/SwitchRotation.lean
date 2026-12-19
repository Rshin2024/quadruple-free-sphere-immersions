import SwitchCoordinates

/-!
# A rotation supported near the bubble

In coordinates (x,q,v) the outgoing axis has initial tangent
(z,√2,0)/√(2+z²). The slope z travels from 1 to -1. Localize this
rotation by a function of x²+q², so reversing its angle is an exact
inverse even in the transition zone.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open MarkedRound (step step_smooth step_range)

variable {L s z : ℝ} {Z : Pt}

theorem step_zero {u v t : ℝ} (h : u < v) (ht : t ≤ u) : step u v t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

theorem step_one {u v t : ℝ} (h : u < v) (ht : v ≤ t) : step u v t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right ht u))

def den (z : ℝ) := Real.sqrt (2+z^2)
def cs (z : ℝ) := Real.sqrt 2 / den z
def sn (z : ℝ) := z / den z

theorem den_pos (z : ℝ) : 0 < den z := by unfold den; positivity

theorem cs_smooth : ContDiff ℝ ∞ cs := by
  have h : ContDiff ℝ ∞ den :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by simp only [id]; positivity)
  exact contDiff_const.div h (fun x => (den_pos x).ne')

theorem sn_smooth : ContDiff ℝ ∞ sn := by
  have h : ContDiff ℝ ∞ den :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by simp only [id]; positivity)
  exact contDiff_id.div h (fun x => (den_pos x).ne')

theorem circle (z : ℝ) : cs z ^ 2 + sn z ^ 2 = 1 := by
  rw [cs,sn,div_pow,div_pow,← add_div,den,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by positivity),div_self (by positivity)]

theorem cs_lower (hz : |z| ≤ 1) : 1 / 2 ≤ cs z := by
  have h : den z ≤ 2 := by
    rw [den, Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hz, sq_abs z]⟩
  rw [cs, le_div_iff₀ (den_pos z)]
  have hh : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

theorem sn_le (z : ℝ) : |sn z| ≤ 1 :=
  abs_le_of_sq_le_sq (by linarith [circle z,sq_nonneg (cs z)]) zero_le_one

@[simp] theorem cs_neg (z : ℝ) : cs (-z) = cs z := by simp [cs,den]
@[simp] theorem sn_neg (z : ℝ) : sn (-z) = -sn z := by simp [sn,den,neg_div]
@[simp] theorem cs_zero : cs 0 = 1 := by simp [cs,den]
@[simp] theorem sn_zero : sn 0 = 0 := by simp [sn]

def spin (z : ℝ) (Z : Pt) : Pt :=
  (cs z * Z.1 + sn z * Z.2.1, cs z * Z.2.1 - sn z * Z.1, Z.2.2)

def radialSq (Z : Pt) := Z.1 ^ 2 + Z.2.1 ^ 2

theorem spin_smooth : ContDiff ℝ ∞ (fun p : ℝ × Pt => spin p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Pt => cs p.1) := cs_smooth.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × Pt => sn p.1) := sn_smooth.comp contDiff_fst
  unfold spin
  exact ((h1.mul contDiff_snd.fst).add (h2.mul contDiff_snd.snd.fst)).prodMk
    (((h1.mul contDiff_snd.snd.fst).sub (h2.mul contDiff_snd.fst)).prodMk contDiff_snd.snd.snd)

@[simp] theorem spin_zero (Z : Pt) : spin 0 Z = Z := by simp [spin]

@[simp] theorem spin_sq (z : ℝ) (Z : Pt) : radialSq (spin z Z) = radialSq Z := by
  simp only [spin, radialSq]
  linear_combination (Z.1^2 + Z.2.1^2) * circle z

@[simp] theorem unspin (z : ℝ) (Z : Pt) : spin (-z) (spin z Z) = Z := by
  simp only [spin,cs_neg,sn_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    linear_combination Z.1 * circle z
  · dsimp only
    linear_combination Z.2.1 * circle z

def fraction (L : ℝ) (Z : Pt) : ℝ :=
  1 - step ((L/2)^2) (L^2) (radialSq Z)

def twist (L z : ℝ) (Z : Pt) : Pt := spin (z * fraction L Z) Z

theorem frac_range (L : ℝ) (Z : Pt) : fraction L Z ∈ Icc (0:ℝ) 1 := by
  have h := step_range ((L/2)^2) (L^2) (radialSq Z)
  unfold fraction
  constructor <;> linarith [h.1,h.2]

theorem frac_smooth (L : ℝ) : ContDiff ℝ ∞ (fraction L) :=
  contDiff_const.sub ((step_smooth _ _).comp
    ((contDiff_fst.pow 2).add (contDiff_snd.fst.pow 2)))

theorem twist_smooth (L : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × Pt => twist L p.1 p.2) :=
  spin_smooth.comp ((contDiff_fst.mul ((frac_smooth L).comp contDiff_snd)).prodMk contDiff_snd)

@[simp] theorem twist_sq (L z : ℝ) (Z : Pt) : radialSq (twist L z Z) = radialSq Z := spin_sq _ _

@[simp] theorem twist_zero (L : ℝ) (Z : Pt) : twist L 0 Z = Z := by simp [twist]

@[simp] theorem untwist (L z : ℝ) (Z : Pt) : twist L (-z) (twist L z Z) = Z := by
  simp only [twist,fraction,spin_sq,neg_mul,unspin]

theorem twist_chart (L z : ℝ) : Chart (twist L z) :=
  Chart.of_inverse ((twist_smooth L).comp (contDiff_const.prodMk contDiff_id))
    ((twist_smooth L).comp (contDiff_const.prodMk contDiff_id)) (untwist L z)

theorem twist_inside (hL : 0 < L) (h : radialSq Z ≤ (L/2)^2) (z : ℝ) :
    twist L z Z = spin z Z := by
  simp [twist, fraction, step_zero (by nlinarith : (L/2)^2 < L^2) h]

theorem twist_outside (hL : 0 < L) (h : L^2 ≤ radialSq Z) (z : ℝ) :
    twist L z Z = Z := by
  simp [twist, fraction, step_one (by nlinarith : (L/2)^2 < L^2) h]

theorem twist_bound (hL : 0 < L) (hu : |Z.1| ≤ L) (z : ℝ) :
    |(twist L z Z).1| ≤ L ∧
    (twist L z Z = Z ∨ |(twist L z Z).2.1| ≤ L) := by
  rcases le_total (L^2) (radialSq Z) with h|h
  · rw [twist_outside hL h]; exact ⟨hu, Or.inl rfl⟩
  rw [← twist_sq L z Z] at h
  unfold radialSq at h
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (twist L z Z).2.1]) hL.le,
    Or.inr (abs_le_of_sq_le_sq (by linarith [sq_nonneg (twist L z Z).1]) hL.le)⟩

end WallSwitch
end
