import TestLabels

/-!
# The ten events and their signs

At fixed v = ±r, the curves are graphs over v. Their values are separated
uniformly for 0 < r ≤ 1/100000. The time formulas here refer to the smooth
loop of TestLoop, which is affine near the crossings.
-/

noncomputable section
namespace TestSpheres

def level (r : ℝ) (s : Bool) := if s then r else -r
def crossing (r : ℝ) (s : Bool) (i : Fin 5) : Param :=
  (disc (labels i) (level r s),level r s)
def crossingPt (r : ℝ) (s : Bool) (i : Fin 5) : Pt := level r s • vertex (labels i)
def fifthResidual (r : ℝ) (s : Bool) (i : Fin 5) : ℝ :=
  residual (crossing r s i) (crossingPt r s i) (z i)
def eventTime (r : ℝ) (s : Bool) (i : Fin 5) :=
  if s then 201 * r + disc (labels i) r else 603 * r - disc (labels i) (-r)

theorem crossing_quadruple (r : ℝ) (s : Bool) (i : Fin 5) (X : Pt) :
    quadruple (labels i) (crossing r s i) X ↔ X = crossingPt r s i := by
  rw [quadruple_iff (labels_strict i).injective]
  exact and_iff_left rfl

theorem fifth_formula (r : ℝ) (s : Bool) (i : Fin 5) :
    fifthResidual r s i = -level r s * ![24,-6,4,-6,24] i := by
  rw [fifthResidual, crossing, crossingPt, event_factor, (data_five i).2.2]

variable {r : ℝ}

theorem fifth_sign (hr : 0 < r) (i : Fin 5) :
    (0 < fifthResidual r true i ↔ i.val % 2 = 1) ∧
    (0 < fifthResidual r false i ↔ i.val % 2 = 0) := by
  rw [fifth_formula,fifth_formula]
  fin_cases i <;> simp [level] <;> constructor <;> linarith

theorem fifth_ne (hr : 0 < r) (s : Bool) (i : Fin 5) : fifthResidual r s i ≠ 0 := by
  rw [fifth_formula]
  apply mul_ne_zero
  · cases s <;> simp [level,hr.ne']
  · fin_cases i <;> simp

theorem fifth_opposite (r : ℝ) (i : Fin 5) :
    fifthResidual r false i = -fifthResidual r true i := by
  simp [fifth_formula,level]

private theorem coeff_bounds (i : Fin 5) :
    0 ≤ slope (labels i) ∧ slope (labels i) ≤ 120 ∧
    0 ≤ sq (vertex (labels i)) ∧ sq (vertex (labels i)) ≤ 8000 := by
  rw [(data_five i).1,(data_five i).2.1]
  fin_cases i <;> simp <;> norm_num

theorem disc_bounds (hr : 0 < r) (hs : r ≤ 1/100000) {v : ℝ} (hv : |v| ≤ r)
    (i : Fin 5) : |disc (labels i) v| < 150 * r := by
  obtain ⟨ha,hb,hc,hd⟩ := coeff_bounds i
  have hq : v ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hr] using hv)
  have h1 := mul_le_mul hv hb ha hr.le
  have h2 := mul_le_mul hq hd hc (sq_nonneg r)
  calc
    _ ≤ |v * slope (labels i)| + |v ^ 2 * sq (vertex (labels i))| := abs_add_le _ _
    _ < 150*r := by
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg (sq_nonneg v), abs_of_nonneg hc]
      nlinarith [mul_le_mul_of_nonneg_left hs hr.le]

theorem top_time (hr : 0 < r) (hs : r ≤ 1/100000) (i : Fin 5) :
    2*r < eventTime r true i ∧ eventTime r true i < 401*r := by
  have h := abs_lt.mp (disc_bounds hr hs (v := r) (by simp [abs_of_pos hr]) i)
  simp only [eventTime, if_true]
  constructor <;> linarith

theorem bottom_time (hr : 0 < r) (hs : r ≤ 1/100000) (i : Fin 5) :
    404*r < eventTime r false i ∧ eventTime r false i < 803*r := by
  have h := abs_lt.mp (disc_bounds hr hs (v := -r) (by simp [abs_of_pos hr]) i)
  simp only [eventTime, Bool.false_eq_true, if_false]
  constructor <;> linarith

theorem event_order (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) :
    StrictAnti (eventTime r s) := by
  have hq := mul_le_mul_of_nonneg_left hs hr.le
  rw [Fin.strictAnti_iff_succ_lt]
  intro j
  unfold eventTime disc
  rw [(data_five j.succ).1, (data_five j.succ).2.1,
      (data_five j.castSucc).1, (data_five j.castSucc).2.1]
  cases s <;> fin_cases j <;> simp <;> nlinarith [sq_nonneg r]

theorem event_injective (hr : 0 < r) (hs : r ≤ 1/100000) :
    Function.Injective (fun a : Bool × Fin 5 => eventTime r a.1 a.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ (h : eventTime r s i = eventTime r t j)
  cases s <;> cases t
  · exact congrArg (Prod.mk false) ((event_order hr hs false).injective h)
  · linarith [(bottom_time hr hs i).1,(top_time hr hs j).2]
  · linarith [(bottom_time hr hs j).1,(top_time hr hs i).2]
  · exact congrArg (Prod.mk true) ((event_order hr hs true).injective h)

end TestSpheres
