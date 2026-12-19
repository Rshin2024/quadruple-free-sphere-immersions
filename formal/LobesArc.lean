import LobesNormals

/-!
# Unit-circle arcs for the rounded two-lobed family

The positive-latitude half has axial coordinate X(s) = k s (s²−3m²).
Its minimum occurs at m. The centre c and multiplier k are chosen so
that X(1)=1+c and X(m) is just to the right of c−1. The transverse
factor of the circle is written with the removable pole cancelled.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Function Topology
open scoped ContDiff

structure Round where
  c : ℝ
  k : ℝ
  m : ℝ
  d : ℝ
  b : ℝ
  center : 0 < c
  overlap : c < 1
  positive : 0 < k
  turning : 0 < m
  small : m < 1/2
  width : 0 < d
  narrow : d < m/2
  stem : 0 < b
  end_value : k * (1-3*m^2) = 1+c
  cutoff : c + 2*k*m^3 < 1
  low : b^2 < 1 - (c+2*k*m^3)^2

namespace Round

variable (R : Round) {s t : ℝ}

def A := 3 * R.m^2
def X (s : ℝ) := R.k * axial R.A s
def circularSq (s : ℝ) := 1 - (R.X s - R.c)^2
def arc (s : ℝ) :=
  Real.sqrt (R.k * (1+s+s^2-R.A) * (1-R.c+R.X s) / (1+s))

theorem A_pos : 0 < R.A := mul_pos (by norm_num) (sq_pos_of_pos R.turning)
theorem A_small : R.A < 3/4 := by unfold A; nlinarith [R.turning,R.small]

theorem X_smooth : ContDiff ℝ ∞ R.X := contDiff_const.mul (axial_smooth _)
theorem X_derivative (s : ℝ) : deriv R.X s = R.k * (3*s^2-R.A) := by
  have hd := (((axial_smooth R.A).differentiable (by simp) s).hasDerivAt.const_mul R.k).deriv
  rw [axial_deriv] at hd
  exact hd

theorem X_odd (s : ℝ) : R.X (-s) = -R.X s := by unfold X axial; ring

theorem X_positive_derivative (hs : R.m < |s|) : 0 < deriv R.X s := by
  rw [R.X_derivative]
  have hh := (sq_lt_sq₀ R.turning.le (abs_nonneg s)).mpr hs
  rw [sq_abs] at hh
  exact mul_pos R.positive (by unfold A; linarith)

theorem X_critical (hs : deriv R.X s = 0) : s = R.m ∨ s = -R.m := by
  rw [R.X_derivative] at hs
  have he := (mul_eq_zero.mp hs).resolve_left R.positive.ne'
  unfold A at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)

@[simp] theorem X_midpoint : R.X 0 = 0 := by simp [X,axial]
@[simp] theorem X_pole : R.X 1 = 1+R.c := by simpa [X,axial,A] using R.end_value
@[simp] theorem X_min : R.X R.m = -2*R.k*R.m^3 := by unfold X axial A; ring

theorem X_lower (hs : 0 ≤ s) : -2*R.k*R.m^3 ≤ R.X s := by
  have h := mul_nonneg (mul_nonneg R.positive.le (sq_nonneg (s-R.m)))
    (show 0 ≤ s+2*R.m by linarith [R.turning])
  unfold X axial A
  linarith only [h]

theorem X_neg (hs : 0 < s) (hu : s ≤ R.m+R.d) : R.X s < 0 := by
  have hb : s < 3*R.m/2 := by linarith [R.narrow]
  have hq : s^2 < R.A := by
    unfold A
    nlinarith [R.turning]
  exact mul_neg_of_pos_of_neg R.positive
    (mul_neg_of_pos_of_neg hs (sub_neg.mpr hq))

theorem X_decreasing : StrictAntiOn R.X (Icc 0 R.m) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) R.X_smooth.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [R.X_derivative]
  apply mul_neg_of_pos_of_neg R.positive
  unfold A
  nlinarith [ht.1,ht.2]

theorem X_increasing : StrictMonoOn R.X (Icc R.m 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) R.X_smooth.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  exact R.X_positive_derivative (ht.1.trans_le (le_abs_self _))

theorem end_band : R.m + R.d < 1 := by linarith [R.small,R.narrow]

theorem arc_argument (hs : 0 ≤ s) :
    0 < R.k * (1+s+s^2-R.A) * (1-R.c+R.X s) / (1+s) := by
  exact div_pos (mul_pos (mul_pos R.positive (by linarith [R.A_small,sq_nonneg s]))
    (by linarith [R.X_lower hs,R.cutoff])) (by linarith)

theorem arc_positive (hs : 0 ≤ s) : 0 < R.arc s := Real.sqrt_pos.mpr (R.arc_argument hs)

theorem arc_smooth (hs : 0 ≤ s) : ContDiffAt ℝ ∞ R.arc s := by
  have hm : ContDiffAt ℝ ∞ (fun t : ℝ => R.k * (1+t+t^2-R.A) * (1-R.c+R.X t) / (1+t)) s := by
    have hx := R.X_smooth
    exact ((contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).add
      (contDiffAt_id.pow 2)).sub contDiffAt_const)).mul
        (contDiffAt_const.add hx.contDiffAt)).div (contDiffAt_const.add contDiffAt_id)
          (by dsimp; linarith)
  exact hm.sqrt (R.arc_argument hs).ne'

theorem arc_circle (hs : 0 ≤ s) : (1-s^2) * R.arc s ^ 2 = R.circularSq s := by
  have hf : 1+R.c-R.X s = (1-s) * R.k * (1+s+s^2-R.A) := by
    rw [← R.end_value]
    unfold X axial A
    ring
  rw [arc,Real.sq_sqrt (R.arc_argument hs).le]
  calc
    _ = (1+R.c-R.X s)*(1-R.c+R.X s) := by
      rw [hf]
      have hp : 1+s ≠ 0 := by linarith
      field_simp
      ring
    _ = _ := by unfold circularSq; ring

theorem circle_above (hs : 0 ≤ s) (hh : R.X s ≤ 0) : R.b^2 < R.circularSq s := by
  have h₁ : 0 ≤ R.c-R.X s := by linarith [R.center]
  have h₂ : R.c - R.X s ≤ R.c+2*R.k*R.m^3 := by linarith [R.X_lower hs]
  unfold circularSq
  linarith [R.low,pow_le_pow_left₀ h₁ h₂ 2]

/-- Solve for the cubic turning point given the distance from the
inner pole to the turn. That distance can be arbitrarily small. -/
theorem choose_turn {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (hu : δ < 1-c) :
    ∃ m k : ℝ, 0 < m ∧ m < 1/2 ∧ 0 < k ∧
      k*(1-3*m^2) = 1+c ∧ c + 2*k*m^3 = 1-δ := by
  let P := fun s : ℝ => 2*(1+c)*s^3 - (1-c-δ)*(1-3*s^2)
  have hp : Continuous P := by unfold P; fun_prop
  have h0 : P 0 < 0 := by dsimp [P]; linarith
  have h1 : 0 < P (1/2) := by dsimp [P]; linarith
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    hp.continuousOn ⟨h0.le,h1.le⟩
  have hl : 0 < m := lt_of_le_of_ne hm.1 (by intro hz; subst m; exact h0.ne he)
  have hh : m < 1/2 := lt_of_le_of_ne hm.2 (by intro hz; subst m; exact h1.ne' he)
  have hq : 0 < 1-3*m^2 := by nlinarith
  refine ⟨m,(1+c)/(1-3*m^2),hl,hh,by positivity,div_mul_cancel₀ _ hq.ne',?_⟩
  unfold P at he
  field_simp
  linarith

end Round
end SphereQ.Lobes
