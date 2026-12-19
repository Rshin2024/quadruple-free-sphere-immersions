import TestNormals

/-!
# One neighborhood for the four- and five-sphere tests

All triples, both near and far, are transverse. Every pair is transverse
at every one of its common points. The near branch stays in the vertical
corridor. These are proved uniformly over an open neighborhood before
the one-parameter tests are selected.
-/

noncomputable section
namespace TestSpheres
open Filter Topology
open scoped ContDiff

def nearPoint (I : Four) (k : Fin 4) (p : Param) :=
  branch (retained I k) (I k) p true

def farPoint (I : Four) (k : Fin 4) (p : Param) :=
  branch (retained I k) (I k) p false

def gap (I : Four) (p : Param) := p.1 - disc I p.2

def departure (s : Bool) (I : Four) (p : Param) :=
  if s then gap I p < 0 else 0 < gap I p

structure TripleChart (I : Four) (k : Fin 4) (p : Param) : Prop where
  linear_pos : 0 < linear (retained I k) (I k) p.2
  rad_pos : 0 < radicand (retained I k) (I k) p
  close : nearAxis (nearPoint I k p)

structure Ready (p : Param) : Prop where
  small_u : |p.1| < 1
  small_v : |p.2| < 1/1000
  chart : ∀ i k, TripleChart (labels i) k p
  triples : ∀ a : Fin 3 → Fin 5, 0 < radicand (z ∘ a) 0 p

/-- A scale on which the entire smooth movie fits inside the common
neighborhood. -/
structure Scale (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/100000
  ready : ∀ p : Param, |p.1| ≤ 201*r → |p.2| ≤ r → Ready p

variable {p : Param} {T : Three} {I : Four} {k : Fin 4} {s : Bool}
  {i j : Fin 5} {X : Pt} {r u t d : ℝ}

theorem rad_origin (hT : ∀ j, 0 < T j) (d : ℝ) : 0 < radicand T d 0 := by
  simpa [radicand,curve,linear] using sq_pos_of_pos (prod3_pos hT)

theorem eventually_rad (hT : ∀ j, 0 < T j) (d : ℝ) :
    ∀ᶠ p in 𝓝 (0 : Param), 0 < radicand T d p :=
  continuousAt_const.eventually_lt (radicand_smooth T d).continuous.continuousAt (rad_origin hT d)

theorem eventually_chart (hI : ∀ j, 0 < I j) (k : Fin 4) :
    ∀ᶠ p in 𝓝 (0 : Param), TripleChart I k p := by
  have ht := retained_pos hI k
  have hc : ContinuousAt (nearPoint I k) 0 :=
    (branch_smooth (rad_origin ht (I k)) true).continuousAt
  have hz : nearPoint I k 0 = 0 := branch_origin ht _
  have hl : ContinuousAt (fun p : Param => linear (retained I k) (I k) p.2) 0 :=
    (linear_smooth _ _).continuous.continuousAt.comp continuousAt_snd
  have h0 : 0 < linear (retained I k) (I k) (0 : Param).2 := by
    rw [Prod.snd_zero,linear_zero]; exact prod3_pos ht
  filter_upwards [continuousAt_const.eventually_lt hl h0,eventually_rad ht (I k),
    hc.fst.abs.eventually_lt continuousAt_const
      (show |(nearPoint I k 0).1| < 1/4 by rw [hz]; norm_num),
    hc.snd.fst.abs.eventually_lt continuousAt_const
      (show |(nearPoint I k 0).2.1| < 1/4 by rw [hz]; norm_num),
    continuousAt_const.eventually_lt hc.snd.snd
      (show -1 < (nearPoint I k 0).2.2 by rw [hz]; norm_num)] with p ha hb hx hy hw
  exact ⟨ha,hb,⟨hx,hy⟩,hw⟩

theorem eventually_ready : ∀ᶠ p in 𝓝 (0 : Param), Ready p := by
  have hu : ContinuousAt (fun p : Param => |p.1|) 0 := by fun_prop
  have hv : ContinuousAt (fun p : Param => |p.2|) 0 := by fun_prop
  have hc : ∀ᶠ p in 𝓝 (0 : Param), ∀ i k, TripleChart (labels i) k p :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_chart (labels_pos i) k
  have ht : ∀ᶠ p in 𝓝 (0 : Param), ∀ a : Fin 3 → Fin 5, 0 < radicand (z ∘ a) 0 p :=
    eventually_all.mpr fun a => eventually_rad (T := z ∘ a) (fun _ => z_pos _) 0
  filter_upwards [hu.eventually_lt continuousAt_const (show |(0 : Param).1| < 1 by norm_num),
    hv.eventually_lt continuousAt_const (show |(0 : Param).2| < 1/1000 by norm_num),
    hc,ht] with p ha hb hd he
  exact ⟨ha,hb,hd,he⟩

theorem scales : ∀ᶠ r in 𝓝[>] (0 : ℝ), Scale r := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp eventually_ready
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/100000 by norm_num)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < ε/201 by positivity)).filter_mono nhdsWithin_le_nhds]
    with r hr hs hu
  refine ⟨hr,hs.le,fun p ha hb => he ?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero]
  exact max_lt (by linarith) (by linarith)

theorem scale_exists : ∃ r, Scale r := scales.exists

theorem Scale.loop_ready (h : Scale r) (t : ℝ) : Ready (loop r t) := by
  obtain ⟨ha,hb,_⟩ := loop_range h.pos t
  exact h.ready _ ha hb

theorem Scale.crossing_ready (h : Scale r) (s : Bool) (i : Fin 5) : Ready (crossing r s i) := by
  rw [← loop_crossing h.pos h.small]
  exact h.loop_ready _

theorem Scale.line_ready (h : Scale r) (hu : |u| ≤ r) : Ready (u,0) :=
  h.ready _ (by dsimp; linarith [h.pos]) (by simpa using h.pos.le)

theorem Ready.positive (h : Ready p) : positive p := radius_positive h.small_u.le h.small_v.le

theorem Ready.transverse (h : Ready p) {a : Fin 3 → Fin 5} (ha : Function.Injective a)
    (hx : triple (z ∘ a) p X) : normalDet (z ∘ a) X ≠ 0 :=
  (regular_triples (z_strict.injective.comp ha) (h.triples a)).1 X hx

theorem Ready.pair (h : Ready p) (hij : i ≠ j)
    (hi : residual p X (z i) = 0) (hj : residual p X (z j) = 0) : pairRegular X (z i) (z j) := by
  have hc : ({i,j} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    simp [hij]
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp at hl
  let a : Fin 3 → Fin 5 := ![i,j,l]
  have ha : Function.Injective a := by
    intro k m
    fin_cases k <;> fin_cases m <;> simp [a,hij,hij.symm,hl.1,hl.2,Ne.symm hl.1,Ne.symm hl.2]
  exact (regular_triples (z_strict.injective.comp ha) (h.triples a)).2 X hi hj

theorem TripleChart.points (h : TripleChart I k p) (hI : StrictMono I) :
    (∀ X, triple (retained I k) p X ↔ X = nearPoint I k p ∨ X = farPoint I k p) ∧
    nearPoint I k p ≠ farPoint I k p ∧
    normalDet (retained I k) (nearPoint I k p) ≠ 0 ∧
    normalDet (retained I k) (farPoint I k p) ≠ 0 := by
  have ht := (retained_strict hI k).injective
  refine ⟨?_,branch_distinct ht h.rad_pos,branch_transverse ht h.rad_pos true,
    branch_transverse ht h.rad_pos false⟩
  intro X
  rw [triple_exhaust ht (I k),and_iff_right h.rad_pos.le]
  rfl

theorem TripleChart.near_curve (h : TripleChart I k p) (he : p.1 = disc I p.2) :
    nearPoint I k p = p.2 • vertex I := by
  have hb := branch_curve h.linear_pos
  rw [curve_eq,← he,coeff_eq] at hb
  exact hb

theorem TripleChart.far_off (h : TripleChart I k p) (hI : StrictMono I) :
    residual p (farPoint I k p) (I k) ≠ 0 := by
  intro he
  have hq := (quadruple_split I p (farPoint I k p) k).mpr
    ⟨branch_triple h.rad_pos.le false,he⟩
  obtain ⟨hx,hu⟩ := (quadruple_iff hI.injective p _).mp hq
  exact (h.points hI).2.1 ((h.near_curve hu).trans hx.symm)

theorem TripleChart.root_side (h : TripleChart I k p) :
    (root (retained I k) (I k) p true < 0 ↔ gap I p < 0) ∧
    (0 < root (retained I k) (I k) p true ↔ 0 < gap I p) := by
  let T := retained I k
  let d := I k
  let A := root T d p true
  have hi : linear T d p.2 + 2 * A * quad T = Real.sqrt (radicand T d p) :=
    root_identity T d p true
  have hp : 0 < linear T d p.2 + A * quad T := by
    linarith only [hi,Real.sqrt_nonneg (radicand T d p),
      (show 0 < linear T d p.2 from h.linear_pos)]
  have he := root_equation h.rad_pos.le true
  rw [curve_eq] at he
  change (A < 0 ↔ p.1 - disc I p.2 < 0) ∧ (0 < A ↔ 0 < p.1 - disc I p.2)
  rw [he]
  exact ⟨⟨fun ha => mul_neg_of_neg_of_pos ha hp,
    fun hh => lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hh) hp.le⟩,
    (mul_pos_iff_of_pos_right hp).symm⟩

theorem TripleChart.eligible_iff (h : TripleChart I k p) (hI : StrictMono I)
    (hs : departure s I p) :
    0 < residual p (nearPoint I k p) (I k) ↔ eligible s k := by
  rw [nearPoint,branch_factor h.rad_pos.le,sub_self,mul_zero,zero_add,mul_pos_iff]
  cases s
  · have hp := h.root_side.2.mpr hs
    simp [hp,not_lt.mpr hp.le,(factors3_sign hI k).2]
  · have hn := h.root_side.1.mpr hs
    simp [hn,not_lt.mpr hn.le,(factors3_sign hI k).1]

/-- The full vertical half-ray, apart from its start, lies in the
geometric exterior of all four participating spheres. -/
theorem TripleChart.upward (h : TripleChart I k p) (hI : StrictMono I) (h1 : ∀ j, 1 ≤ I j)
    (hs : departure s I p) (he : eligible s k) (ht : 0 < t) :
    corridor (up (nearPoint I k p) t) ∧ ∀ j, 0 < residual p (up (nearPoint I k p) t) (I j) := by
  refine ⟨step_up_corridor h.close.1 t,fun j => exterior_above h.close.2 (h1 j) ?_ ht⟩
  by_cases hj : j = k
  · subst j
    exact ((h.eligible_iff hI hs).mpr he).le
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  exact (branch_triple h.rad_pos.le true l).ge

end TestSpheres
