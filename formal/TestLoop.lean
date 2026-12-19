import TestEvents
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth closed parameter movie with exactly ten events

The loop starts at (-200r,0). It traverses the top edge from left to
right, and the bottom from right to left. Smooth cutoffs make it stationary
at the endpoints and smooth at the corners. The cutoffs never affect a
crossing. The assertions concern all real times.
-/

noncomputable section
namespace TestSpheres
open Filter Topology
open scoped ContDiff

private def step (r t : ℝ) := Real.smoothTransition (t / r)
private def ramp (r t : ℝ) := t * step r t - (t - 400*r) * step r (t - 400*r)

def loop (r t : ℝ) : Param :=
  (-200*r + ramp r (t-r) - ramp r (t-403*r),
    r * step r t - 2*r * step r (t-402*r) + r * step r (t-804*r))

theorem loop_smooth (r : ℝ) : ContDiff ℝ ∞ (loop r) := by
  have hs : ContDiff ℝ ∞ (step r) :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => t/r) by fun_prop)
  have hg : ContDiff ℝ ∞ (ramp r) := by unfold ramp; fun_prop
  unfold loop
  fun_prop

variable {r t : ℝ}

private theorem step_before (hr : 0 < r) (ht : t ≤ 0) : step r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hr.le)

private theorem step_after (hr : 0 < r) (ht : r ≤ t) : step r t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr ht)

private theorem step_range (r t : ℝ) : 0 ≤ step r t ∧ step r t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem ramp_before (hr : 0 < r) (ht : t ≤ 0) : ramp r t = 0 := by
  rw [ramp,step_before hr ht,step_before hr (show t-400*r ≤ 0 by linarith)]
  ring

private theorem ramp_after (hr : 0 < r) (ht : 401*r ≤ t) : ramp r t = 400*r := by
  rw [ramp,step_after hr (show r ≤ t by linarith),
    step_after hr (show r ≤ t-400*r by linarith)]
  ring

private theorem ramp_middle (hr : 0 < r) (ht : r ≤ t) (hu : t ≤ 400*r) : ramp r t = t := by
  rw [ramp,step_after hr ht,step_before hr (by linarith)]
  ring

private theorem ramp_range (hr : 0 < r) (ht : 0 ≤ t) (hu : t ≤ 401*r) :
    0 ≤ ramp r t ∧ ramp r t ≤ 401*r ∧
    (50*r < ramp r t → ramp r t < 350*r → r < t ∧ t < 400*r) := by
  by_cases h : t ≤ r
  · rw [ramp,step_before hr (show t-400*r ≤ 0 by linarith),mul_zero,sub_zero]
    obtain ⟨hl,hh⟩ := step_range r t
    have hh' := mul_le_mul_of_nonneg_left hh ht
    exact ⟨mul_nonneg ht hl,by linarith, fun h' => by exfalso; linarith⟩
  by_cases k : 400*r ≤ t
  · rw [ramp,step_after hr (show r ≤ t by linarith),mul_one]
    obtain ⟨hl,hh⟩ := step_range r (t-400*r)
    have hl' := mul_nonneg (sub_nonneg.mpr k) hl
    have hh' := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr k)
    exact ⟨by linarith,by linarith,fun _ h' => by exfalso; linarith⟩
  rw [ramp_middle hr (by linarith) (by linarith)]
  exact ⟨ht,hu,fun _ _ => ⟨by linarith,by linarith⟩⟩

theorem loop_before (hr : 0 < r) (ht : t ≤ 0) : loop r t = (-200*r,0) := by
  rw [loop, ramp_before hr (show t-r ≤ 0 by linarith),
    ramp_before hr (show t-403*r ≤ 0 by linarith),
    step_before hr ht,step_before hr (show t-402*r ≤ 0 by linarith),
    step_before hr (show t-804*r ≤ 0 by linarith)]
  simp

theorem loop_after (hr : 0 < r) (ht : 805*r ≤ t) : loop r t = (-200*r,0) := by
  rw [loop,ramp_after hr (show 401*r ≤ t-r by linarith),
    ramp_after hr (show 401*r ≤ t-403*r by linarith),
    step_after hr (show r ≤ t by linarith),step_after hr (show r ≤ t-402*r by linarith),
    step_after hr (show r ≤ t-804*r by linarith)]
  apply Prod.ext <;> dsimp <;> ring

private theorem loop_top (hr : 0 < r) (hl : r ≤ t) (hh : t ≤ 402*r) :
    loop r t = (-200*r + ramp r (t-r),r) := by
  rw [loop,ramp_before hr (show t-403*r ≤ 0 by linarith),
    step_after hr hl,step_before hr (show t-402*r ≤ 0 by linarith),
    step_before hr (show t-804*r ≤ 0 by linarith)]
  simp

private theorem loop_bottom (hr : 0 < r) (hl : 403*r ≤ t) (hh : t ≤ 804*r) :
    loop r t = (200*r - ramp r (t-403*r),-r) := by
  rw [loop,ramp_after hr (show 401*r ≤ t-r by linarith),step_after hr (show r ≤ t by linarith),
    step_after hr (show r ≤ t-402*r by linarith),step_before hr (show t-804*r ≤ 0 by linarith)]
  apply Prod.ext <;> dsimp <;> ring

theorem top_affine (hr : 0 < r) (hl : 2*r ≤ t) (hh : t ≤ 401*r) :
    loop r t = (t-201*r,r) := by
  rw [loop_top hr (by linarith) (by linarith),ramp_middle hr (by linarith) (by linarith)]
  apply Prod.ext <;> dsimp
  ring

theorem bottom_affine (hr : 0 < r) (hl : 404*r ≤ t) (hh : t ≤ 803*r) :
    loop r t = (603*r-t,-r) := by
  rw [loop_bottom hr (by linarith) (by linarith),ramp_middle hr (by linarith) (by linarith)]
  apply Prod.ext <;> dsimp
  ring

/-- Uniform bounds, and localization of every possible discriminant
point to the open affine portions of the two sweeps. -/
theorem loop_range (hr : 0 < r) (t : ℝ) :
    |(loop r t).1| ≤ 201*r ∧ |(loop r t).2| ≤ r ∧
    (|(loop r t).1| < 150*r → (2*r < t ∧ t < 401*r) ∨ (404*r < t ∧ t < 803*r)) := by
  rw [abs_le,abs_le,abs_lt]
  rcases le_or_gt t r with h|h
  · rw [loop,ramp_before hr (show t-r ≤ 0 by linarith),
      ramp_before hr (show t-403*r ≤ 0 by linarith),
      step_before hr (show t-402*r ≤ 0 by linarith),step_before hr (show t-804*r ≤ 0 by linarith)]
    obtain ⟨ha,hb⟩ := step_range r t
    dsimp
    refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩,fun h' => by exfalso; linarith⟩
    · linarith [mul_nonneg hr.le ha]
    · linarith [mul_le_mul_of_nonneg_left hb hr.le]
  rcases le_or_gt t (402*r) with k|k
  · rw [loop_top hr h.le k]
    obtain ⟨ha,hb,hc⟩ := ramp_range hr (t := t-r) (by linarith) (by linarith)
    dsimp
    refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,le_rfl⟩,fun h' => .inl ?_⟩
    obtain ⟨_,_⟩ := hc (by linarith) (by linarith)
    constructor <;> linarith
  rcases le_or_gt t (403*r) with l|l
  · rw [loop,ramp_after hr (show 401*r ≤ t-r by linarith),
      ramp_before hr (show t-403*r ≤ 0 by linarith),step_after hr h.le,
      step_before hr (show t-804*r ≤ 0 by linarith)]
    obtain ⟨ha,hb⟩ := step_range r (t-402*r)
    dsimp
    refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩,fun h' => by exfalso; linarith⟩
    · linarith [mul_le_mul_of_nonneg_left hb hr.le]
    · linarith [mul_nonneg hr.le ha]
  rcases le_or_gt t (804*r) with m|m
  · rw [loop_bottom hr l.le m]
    obtain ⟨ha,hb,hc⟩ := ramp_range hr (t := t-403*r) (by linarith) (by linarith)
    dsimp
    refine ⟨⟨by linarith,by linarith⟩,⟨le_rfl,by linarith⟩,fun h' => .inr ?_⟩
    obtain ⟨_,_⟩ := hc (by linarith) (by linarith)
    constructor <;> linarith
  rw [loop,ramp_after hr (show 401*r ≤ t-r by linarith),
    ramp_after hr (show 401*r ≤ t-403*r by linarith),
    step_after hr h.le,step_after hr (show r ≤ t-402*r by linarith)]
  obtain ⟨ha,hb⟩ := step_range r (t-804*r)
  dsimp
  refine ⟨⟨by linarith,by linarith⟩,⟨?_,?_⟩,fun h' => by exfalso; linarith⟩
  · linarith [mul_nonneg hr.le ha]
  · linarith [mul_le_mul_of_nonneg_left hb hr.le]


theorem loop_crossing (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5) :
    loop r (eventTime r s i) = crossing r s i := by
  cases s
  · obtain ⟨hl,hh⟩ := bottom_time hr hs i
    rw [bottom_affine hr hl.le hh.le]
    simp [crossing,level,eventTime]
  · obtain ⟨hl,hh⟩ := top_time hr hs i
    rw [top_affine hr hl.le hh.le]
    simp [crossing,level,eventTime]

theorem loop_quadruple (hr : 0 < r) (hs : r ≤ 1/100000) (i : Fin 5) (t : ℝ) (X : Pt) :
    quadruple (labels i) (loop r t) X ↔
      ∃ s, t = eventTime r s i ∧ X = crossingPt r s i := by
  constructor
  · intro h
    obtain ⟨hx,hu⟩ := (quadruple_iff (labels_strict i).injective _ _).mp h
    obtain ⟨_,hv,ht⟩ := loop_range hr t
    rcases ht (hu.symm ▸ disc_bounds hr hs hv i) with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [top_affine hr ha.le hb.le] at hx hu
      refine ⟨true,?_,hx⟩
      dsimp [eventTime] at hu ⊢
      linarith
    · rw [bottom_affine hr ha.le hb.le] at hx hu
      refine ⟨false,?_,hx⟩
      dsimp [eventTime] at hu ⊢
      linarith
  · rintro ⟨s,rfl,rfl⟩
    rw [loop_crossing hr hs, crossing_quadruple]

def eventSet (r : ℝ) := {t | ∃ i X, quadruple (labels i) (loop r t) X}

theorem event_set (hr : 0 < r) (hs : r ≤ 1/100000) :
    eventSet r = Set.range (fun a : Bool × Fin 5 => eventTime r a.1 a.2) := by
  ext t
  constructor
  · rintro ⟨i,X,h⟩
    obtain ⟨s,ht,_⟩ := (loop_quadruple hr hs i t X).mp h
    exact ⟨(s,i),ht.symm⟩
  · rintro ⟨⟨s,i⟩,rfl⟩
    exact ⟨i,_,(loop_quadruple hr hs i _ _).mpr ⟨s,rfl,rfl⟩⟩

theorem exactly_ten (hr : 0 < r) (hs : r ≤ 1/100000) : (eventSet r).ncard = 10 := by
  rw [event_set hr hs,Set.ncard_range_of_injective (event_injective hr hs)]
  simp [Nat.card_eq_fintype_card]

def velocity (s : Bool) : ℝ := if s then 1 else -1

theorem velocity_ne (s : Bool) : velocity s ≠ 0 := by cases s <;> simp [velocity]

theorem loop_germ (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5) :
    ∀ᶠ t in 𝓝 (eventTime r s i), loop r t =
      ((crossing r s i).1 + velocity s * (t - eventTime r s i), level r s) := by
  cases s
  · obtain ⟨ha,hb⟩ := bottom_time hr hs i
    filter_upwards [eventually_gt_nhds ha,eventually_lt_nhds hb] with t hl hh
    rw [bottom_affine hr hl.le hh.le]
    simp only [crossing,velocity,eventTime,level,Bool.false_eq_true,if_false]
    apply Prod.ext <;> dsimp
    ring
  · obtain ⟨ha,hb⟩ := top_time hr hs i
    filter_upwards [eventually_gt_nhds ha,eventually_lt_nhds hb] with t hl hh
    rw [top_affine hr hl.le hh.le]
    simp only [crossing,velocity,eventTime,level,if_true]
    apply Prod.ext <;> dsimp
    ring

theorem loop_transverse (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5) :
    HasDerivAt (fun t => (loop r t).1 - disc (labels i) (loop r t).2)
      (velocity s) (eventTime r s i) ∧ velocity s ≠ 0 := by
  refine ⟨?_,velocity_ne s⟩
  have h := ((hasDerivAt_id' (eventTime r s i)).sub_const (eventTime r s i)).const_mul (velocity s)
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [loop_germ hr hs s i] with t ht
  rw [ht]
  dsimp [crossing]
  ring

/-- An event-free punctured interval, simultaneously for all five
possible quadruples. -/
theorem loop_isolated (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5) :
    ∀ᶠ t in 𝓝 (eventTime r s i), ∀ j X, quadruple (labels j) (loop r t) X →
      t = eventTime r s i ∧ j = i ∧ X = crossingPt r s i := by
  have h : ∀ᶠ t in 𝓝 (eventTime r s i), ∀ a : Bool × Fin 5,
      t = eventTime r a.1 a.2 → a = (s,i) := by
    rw [eventually_all]
    intro a
    by_cases ha : a = (s,i)
    · exact Eventually.of_forall fun _ _ => ha
    have hne : eventTime r s i ≠ eventTime r a.1 a.2 :=
      (event_injective hr hs).ne (Ne.symm ha)
    filter_upwards [continuousAt_id.eventually_ne hne] with t ht
    exact fun he => (ht he).elim
  filter_upwards [h] with t ht j X hx
  obtain ⟨u,hu,hX⟩ := (loop_quadruple hr hs j t X).mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ht (u,j) hu)
  exact ⟨hu,rfl,hX⟩

end TestSpheres
