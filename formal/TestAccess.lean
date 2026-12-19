import TestNeighborhood

/-!
# Departure slices and the fifth wall

The eligibility test uses the actual near triple of the retained three
spheres. The fifth-sheet residual has the sign of the event at all four
nearby triples throughout a common interval. In the interior case the
vertical path has one transverse wall crossing, with exactly one preimage
on the full five-sphere source.
-/

noncomputable section
namespace TestSpheres
open Filter Topology
open scoped ContDiff

def outsideFive (p : Param) (X : Pt) :=
  ∀ j : Fin 5, 0 < residual p X (z j)

def freeFive (p : Param) (X : Pt) :=
  ∀ j : Fin 5, residual p X (z j) ≠ 0

def FifthStable (r : ℝ) (s : Bool) (i : Fin 5) (p : Param) :=
  ∀ k, (0 < residual p (nearPoint (labels i) k p) (z i) ↔ 0 < fifthResidual r s i) ∧
    (residual p (nearPoint (labels i) k p) (z i) < 0 ↔ fifthResidual r s i < 0)

structure Wall (p : Param) (i : Fin 5) (X : Pt) (t : ℝ) : Prop where
  positive_time : 0 < t
  below_top : (up X t).2.2 < 200
  in_corridor : corridor (up X t)
  at_wall : residual p (up X t) (z i) = 0
  other_exterior : ∀ j, j ≠ i → 0 < residual p (up X t) (z j)
  single : ∃! a, fiveMap p a = up X t
  transverse : ∃ m, 0 < m ∧ HasDerivAt (fun u => residual p (up X u) (z i)) m t
  before : ∀ u, 0 < u → u < t → freeFive p (up X u) ∧ residual p (up X u) (z i) < 0
  after : ∀ u, t < u → outsideFive p (up X u)

structure Access (r : ℝ) (s : Bool) (i : Fin 5) (p : Param) (X : Pt) : Prop where
  corridor : ∀ t : ℝ, TestSpheres.corridor (up X t)
  retained : ∀ t, 0 < t → ∀ j, j ≠ i → 0 < residual p (up X t) (z j)
  outside : 0 < fifthResidual r s i → ∀ t, 0 < t → outsideFive p (up X t)
  inside : fifthResidual r s i < 0 → ∃! t, Wall p i X t

variable {p : Param} {T : Three} {I : Four} {k : Fin 4} {s : Bool}
  {i j : Fin 5} {X : Pt} {r v t d : ℝ}

theorem single_at_wall (hp : positive p) (he : residual p X (z i) = 0)
    (ho : ∀ j, j ≠ i → 0 < residual p X (z j)) : ∃! a, fiveMap p a = X := by
  obtain ⟨q,hq⟩ := (surface_iff (hp i)).mp he
  refine ⟨(i,q),hq,fun a ha => fiber_same_label hp (ha.trans hq.symm) ?_⟩
  by_contra hn
  exact (ho a.1 hn).ne' ((surface_iff (hp _)).mpr ⟨a.2,ha⟩)

theorem wall_unique (hp : Ready p) (hc : corridor X)
    (hi : residual p X (z i) < 0)
    (ho : ∀ t, 0 < t → ∀ j, j ≠ i → 0 < residual p (up X t) (z j)) :
    ∃! t, Wall p i X t := by
  obtain ⟨t,ht,he,hd,hu,hl,hh⟩ := rising_exit hi
  refine ⟨t,?_,fun u hw => (hu u hw.positive_time.le).mp hw.at_wall⟩
  have htop : (up X t).2.2 < 200 := by
    by_contra! hn
    exact (outside_box (abs_lt.mp hp.small_u).2.le hp.small_v.le (.inr (.inl hn)) i).ne' he
  refine ⟨ht,htop,step_up_corridor hc t,he,ho t ht,
    single_at_wall hp.positive he (ho t ht),hd,?_,?_⟩
  · intro u hu hlt
    have hh' := hl u hu.le hlt
    refine ⟨fun j => ?_,hh'⟩
    by_cases hj : j = i
    · subst j; exact hh'.ne
    exact (ho u hu j hj).ne'
  · intro u hu j
    by_cases hj : j = i
    · subst j; exact hh u hu
    exact ho u (ht.trans hu) j hj

theorem residual_continuousAt {f : Param → Pt} (hf : ContinuousAt f p) (w : ℝ) :
    ContinuousAt (fun u => residual u (f u) w) p := by
  unfold residual sq
  fun_prop

theorem Scale.fifth_stable (h : Scale r) (s : Bool) (i : Fin 5) :
    ∀ᶠ p in 𝓝 (crossing r s i), FifthStable r s i p := by
  unfold FifthStable
  rw [eventually_all]
  intro k
  let q := crossing r s i
  let f := fun p => residual p (nearPoint (labels i) k p) (z i)
  have hq := (h.crossing_ready s i).chart i k
  have hc : ContinuousAt (nearPoint (labels i) k) q :=
    (branch_smooth hq.rad_pos true).continuousAt
  have hf : ContinuousAt f q := residual_continuousAt hc _
  have he : f q = fifthResidual r s i := by
    have eq := hq.near_curve rfl
    unfold f q
    rw [eq]
    rfl
  rcases (fifth_ne h.pos s i).lt_or_gt with hn|hp
  · have hl := hf.eventually_lt continuousAt_const (show f q < 0 by rw [he]; exact hn)
    filter_upwards [hl] with p ht
    exact ⟨iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hn.le),iff_of_true ht hn⟩
  · have hl := continuousAt_const.eventually_lt hf (show 0 < f q by rw [he]; exact hp)
    filter_upwards [hl] with p ht
    exact ⟨iff_of_true ht hp,iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hp.le)⟩

theorem Scale.fifth_chart (h : Scale r) (s : Bool) (i : Fin 5) :
    ∀ᶠ a : Param × Pt in 𝓝 (crossing r s i,crossingPt r s i),
      residual a.1 a.2 (z i) ≠ 0 := by
  have hc : Continuous (fun a : Param × Pt => residual a.1 a.2 (z i)) := by
    unfold residual sq; fun_prop
  exact hc.continuousAt.eventually_ne (fifth_ne h.pos s i)

theorem access (hp : Ready p) (hf : FifthStable r s i p) {b : Bool}
    (hs : departure b (labels i) p) (he : eligible b k) :
    Access r s i p (nearPoint (labels i) k p) := by
  have hc := hp.chart i k
  have ho (t : ℝ) (ht : 0 < t) (j : Fin 5) (hj : j ≠ i) :
      0 < residual p (up (nearPoint (labels i) k p) t) (z j) := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact (hc.upward (labels_strict i) (fun _ => (z_bounds _).1) hs he ht).2 l
  refine ⟨step_up_corridor hc.close.1,ho,?_,?_⟩
  · intro hpos t ht j
    by_cases hj : j = i
    · subst j
      exact exterior_above hc.close.2 (z_bounds i).1 ((hf k).1.mpr hpos).le ht
    exact ho t ht j hj
  · intro hneg
    exact wall_unique hp hc.close.1 ((hf k).2.mpr hneg) ho

/-- Both ends of a sufficiently short comparison interval have the
right sign, including simultaneous persistence at every omitted triple. -/
structure ComparisonSlice (r : ℝ) (s : Bool) (i : Fin 5) (t : ℝ) : Prop where
  regular : Ready (loop r t)
  no_four : ∀ X, ¬fourDistinct (fiveMap (loop r t)) X
  stable : FifthStable r s i (loop r t)
  side : departure (if t < eventTime r s i then s else !s) (labels i) (loop r t)
  omissions : ∀ k,
    (0 < residual (loop r t) (nearPoint (labels i) k (loop r t)) (labels i k) ↔
      eligible (if t < eventTime r s i then s else !s) k) ∧
    (eligible (if t < eventTime r s i then s else !s) k →
      Access r s i (loop r t) (nearPoint (labels i) k (loop r t)))

theorem Scale.comparison_interval (h : Scale r) (s : Bool) (i : Fin 5) :
    ∀ᶠ t in 𝓝 (eventTime r s i), t ≠ eventTime r s i → ComparisonSlice r s i t := by
  have ht : Tendsto (loop r) (𝓝 (eventTime r s i)) (𝓝 (crossing r s i)) := by
    rw [← loop_crossing h.pos h.small]
    exact (loop_smooth r).continuous.continuousAt
  filter_upwards [ht.eventually (h.fifth_stable s i),loop_germ h.pos h.small s i,
    loop_isolated h.pos h.small s i] with t hf hg hu hne
  have hp := h.loop_ready t
  have hd : departure (if t < eventTime r s i then s else !s) (labels i) (loop r t) := by
    rw [hg]
    rcases hne.lt_or_gt with hl|hl
    · rw [if_pos hl]
      cases s <;> simp only [departure,gap,crossing,velocity,if_true,Bool.false_eq_true,
        if_false] <;> linarith
    · rw [if_neg (not_lt.mpr hl.le)]
      cases s <;> simp only [departure,gap,crossing,velocity,Bool.not_true,Bool.not_false,
        if_true,Bool.false_eq_true,if_false] <;> linarith
  refine ⟨hp,?_,hf,hd,fun k => ⟨(hp.chart i k).eligible_iff (labels_strict i) hd,
    access hp hf hd⟩⟩
  intro X hx
  obtain ⟨j,hj⟩ := (fiveMap_iff hp.positive).mp hx
  exact hne (hu j X hj).1

theorem Scale.comparison_ends (h : Scale r) (s : Bool) (i : Fin 5) :
    ∃ ε > 0, ∀ w, 0 < w → w ≤ ε →
      ComparisonSlice r s i (eventTime r s i - w) ∧
      ComparisonSlice r s i (eventTime r s i + w) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (h.comparison_interval s i)
  refine ⟨δ/2,by positivity,fun w hw hs => ⟨hd ?_ (by linarith),hd ?_ (by linarith)⟩⟩
  all_goals rw [Real.dist_eq,abs_lt]; constructor <;> linarith

end TestSpheres
