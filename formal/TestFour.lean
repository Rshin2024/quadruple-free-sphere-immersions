import TestManifold

/-!
# A smooth four-sphere test with one event

The clock is linear on a neighborhood of the crossing and stationary
on both tails. All four orientations can be chosen independently.
-/

noncomputable section
namespace TestSpheres
open Filter Topology
open scoped ContDiff

def fourPath (r t : ℝ) : Param :=
  (-r + (t+r) * Real.smoothTransition (2*(t+r)/r) +
    (r-t) * Real.smoothTransition ((2*t-r)/r),0)

variable {r t : ℝ}

theorem four_smooth (r : ℝ) : ContDiff ℝ ∞ (fourPath r) := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold fourPath
  fun_prop

theorem four_before (hr : 0 < r) (ht : t ≤ -r) : fourPath r t = (-r,0) := by
  rw [fourPath,Real.smoothTransition.zero_of_nonpos
    (show 2*(t+r)/r ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
  simp

theorem four_after (hr : 0 < r) (ht : r ≤ t) : fourPath r t = (r,0) := by
  rw [fourPath,Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2*(t+r)/r by rw [one_le_div hr]; linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr (by linarith))]
  apply Prod.ext <;> dsimp
  ring

theorem four_middle (hr : 0 < r) (hl : -r/2 ≤ t) (hu : t ≤ r/2) : fourPath r t = (t,0) := by
  rw [fourPath,Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2*(t+r)/r by rw [one_le_div hr]; linarith),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
  apply Prod.ext <;> dsimp
  ring

theorem four_germ (hr : 0 < r) : ∀ᶠ t in 𝓝 (0 : ℝ), fourPath r t = (t,0) := by
  filter_upwards [eventually_gt_nhds (show -r/2 < 0 by linarith),
    eventually_lt_nhds (show 0 < r/2 by linarith)] with t hl hh
  exact four_middle hr hl.le hh.le

theorem four_range (hr : 0 < r) (t : ℝ) :
    |(fourPath r t).1| ≤ r ∧ ((fourPath r t).1 < 0 ↔ t < 0) ∧
      (0 < (fourPath r t).1 ↔ 0 < t) := by
  rw [abs_le]
  rcases le_or_gt t (-r) with h|h
  · rw [four_before hr h]
    dsimp
    exact ⟨⟨le_rfl,by linarith⟩,iff_of_true (by linarith) (by linarith),
      iff_of_false (by linarith) (by linarith)⟩
  rcases lt_or_ge t (-r/2) with l|l
  · rw [fourPath,Real.smoothTransition.zero_of_nonpos
      (show (2*t-r)/r ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    dsimp
    have ha := mul_nonneg (show 0 ≤ t+r by linarith)
      (Real.smoothTransition.nonneg (2*(t+r)/r))
    have hb := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (2*(t+r)/r))
      (show 0 ≤ t+r by linarith)
    exact ⟨⟨by linarith,by linarith⟩,iff_of_true (by linarith) (by linarith),
      iff_of_false (by linarith) (by linarith)⟩
  rcases le_or_gt t (r/2) with u|u
  · rw [four_middle hr l u]
    exact ⟨⟨show -r ≤ t by linarith,show t ≤ r by linarith⟩,Iff.rfl,Iff.rfl⟩
  rcases le_or_gt r t with w|w
  · rw [four_after hr w]
    dsimp
    exact ⟨⟨by linarith,le_rfl⟩,iff_of_false (by linarith) (by linarith),
      iff_of_true hr (by linarith)⟩
  rw [fourPath,Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2*(t+r)/r by rw [one_le_div hr]; linarith)]
  dsimp
  have ha := mul_nonneg (show 0 ≤ r-t by linarith)
    (Real.smoothTransition.nonneg ((2*t-r)/r))
  have hb := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((2*t-r)/r))
    (show 0 ≤ r-t by linarith)
  exact ⟨⟨by linarith,by linarith⟩,iff_of_false (by linarith) (by linarith),
    iff_of_true (by linarith) (by linarith)⟩

theorem Scale.four_ready (h : Scale r) (t : ℝ) : Ready (fourPath r t) :=
  h.line_ready (four_range h.pos t).1

theorem Scale.four_regular (h : Scale r) (i : Fin 5) (b : Bool) :
    SphereQ.Allowed Set.univ (roundMovie (fourPath r) i b) :=
  round_allowed (four_smooth r) (fun u => (h.four_ready u).positive i) b

theorem Scale.four_event (h : Scale r) (b : Fin 4 → Bool) (t : ℝ) (X : Pt) :
    fourDistinct (assembledFour (fourPath r t) b) X ↔ X = 0 ∧ t = 0 := by
  rw [oriented_four]
  have he := fourMap_event _ (h.four_ready t).small_u.le X
  have hr := (four_range h.pos t).2
  have ht : (fourPath r t).1 = 0 ↔ t = 0 := by
    constructor
    · intro hz
      rcases lt_trichotomy t 0 with hh|hh|hh
      · linarith [hr.1.mpr hh]
      · exact hh
      · linarith [hr.2.mpr hh]
    · rintro rfl
      rw [four_middle h.pos (by linarith [h.pos]) (by linarith [h.pos])]
  rw [ht] at he
  exact he

theorem Scale.four_omissions (h : Scale r) (ht : t ≠ 0) (k : Fin 4) :
    let X := nearPoint (labels 4) k (fourPath r t)
    triple (retained (labels 4) k) (fourPath r t) X ∧
    (0 < residual (fourPath r t) X (labels 4 k) ↔
      if t < 0 then k = 0 ∨ k = 2 else k = 1 ∨ k = 3) ∧
    (0 < residual (fourPath r t) X (labels 4 k) → ∀ w, 0 < w →
      corridor (up X w) ∧ ∀ j, 0 < residual (fourPath r t) (up X w) (labels 4 j)) := by
  let s : Bool := decide (t < 0)
  have hs : departure s (labels 4) (fourPath r t) := by
    have he : gap (labels 4) (fourPath r t) = (fourPath r t).1 := by
      rw [gap,show (fourPath r t).2 = 0 from rfl]
      simp [disc]
    unfold departure s
    rw [he]
    rcases ht.lt_or_gt with hn|hp
    · rw [decide_eq_true hn]
      exact (four_range h.pos t).2.1.mpr hn
    · rw [decide_eq_false (not_lt.mpr hp.le)]
      exact (four_range h.pos t).2.2.mpr hp
  have hc := (h.four_ready t).chart 4 k
  have he := hc.eligible_iff (labels_strict 4) hs
  refine ⟨branch_triple hc.rad_pos.le true,he.trans ?_,fun hh w hw =>
    hc.upward (labels_strict 4) (fun _ => (z_bounds _).1) hs (he.mp hh) hw⟩
  by_cases hn : t < 0
  · rw [if_pos hn,show s = true from decide_eq_true hn]
    exact (eligibility_pairs k).1
  · rw [if_neg hn,show s = false from decide_eq_false hn]
    exact (eligibility_pairs k).2

end TestSpheres
