import SphereCrossing
import SpherePath
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Counting actual events and decomposing a smooth homotopy

A movie is required to have an ordinary transverse fourfold event
whenever a time slice is not quadruple-free. Transversality at double
or triple tangencies elsewhere is immaterial here. The finiteness of
the list of events follows from the differential and compactness
hypotheses; it is not assumed.
-/

noncomputable section
open Set Function Metric Filter ChartMovie ChartMovie.Crossing
open scoped Topology Manifold ContDiff
namespace SphereQ

def singular (F : Movie) := {s | ¬Free (F s)}
def times (F : Movie) (a b : ℝ) := Icc a b ∩ singular F

def TransverseOn (F : Movie) (a b : ℝ) :=
  ∀ t ∈ times F a b, ∃ y p A, Ordinary F t y p A

variable {F : Movie} {a b t s : ℝ} {y : Y} {p : Fin 4 → S} {A : World →L[ℝ] Levels}
  {u : U}

theorem Ordinary.singular (h : Ordinary F t y p A) : t ∈ SphereQ.singular F :=
  fun h0 => h0 y p ⟨h.distinct,h.value⟩

theorem Regular.closed_singular (h : Regular F) : IsClosed (singular F) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have h0 : Free (F t) := not_not.mp ht
  have hh := (firstOrder_of_continuous (slices_continuous h.1)).free (t:=t) (h.2 t) h0
  exact hh.mono fun _ h' => not_not.mpr h'

theorem Ordinary.isolated (ho : Ordinary F t y p A) (h : Regular F) :
    ∀ᶠ s in 𝓝 t, s ≠ t → Free (F s) := by
  have ht : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y:=t))).tendsto t
  filter_upwards [ht.eventually (ho.at_other_times h)] with s hs
  intro hn
  simpa only [add_sub_cancel] using hs (sub_ne_zero.mpr hn)

theorem TransverseOn.finite (ht : TransverseOn F a b) (h : Regular F) :
    (times F a b).Finite := by
  refine (isCompact_Icc.inter_right h.closed_singular).finite ?_
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro t ht'
  obtain ⟨y,q,A,hq⟩ := ht t ht'
  obtain ⟨V,hV,hop,hm⟩ := _root_.mem_nhds_iff.mp (hq.isolated h)
  refine ⟨V,hop,Set.ext fun s => ?_⟩
  constructor
  · rintro ⟨hs,hf⟩
    exact show s = t from Classical.byContradiction fun hn => hf.2 (hV hs hn)
  · rintro rfl
    exact ⟨hm,ht'⟩

theorem TransverseOn.mono (h : TransverseOn F a b) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) : TransverseOn F a' b' :=
  fun t ht => h t ⟨⟨ha.trans ht.1.1,ht.1.2.trans hb⟩,ht.2⟩

theorem Regular.free_interval (hr : Regular F) (hu : ∀ r x, F r x ∈ u)
    (hab : a ≤ b) (h : ∀ r ∈ Icc a b, Free (F r)) : Joined u (F a) (F b) := by
  let σ := Real.smoothTransition
  let φ := fun t : ℝ => a + σ t * (b - a)
  have hd : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have H : Allowed u (fun t => F (φ t)) := by
    refine ⟨hr.1.retime hd,fun t => ⟨hr.2 _,h (φ t) ?_,hu _⟩⟩
    have h1 : 0 ≤ σ t := Real.smoothTransition.nonneg t
    have h2 : σ t ≤ 1 := Real.smoothTransition.le_one t
    unfold φ
    constructor <;> nlinarith
  exact ⟨_,H,by simp [φ,σ],by simp [φ,σ]⟩

def At (u : U) (f : Map) (x : Classes u) : Prop :=
  ∃ h : Good u f, cls ⟨f,h⟩ = x

theorem At.unique {f g : Map} {x z : Classes u} (hx : At u f x) (hz : At u g z)
    (hj : Joined u f g) : x = z := by
  obtain ⟨hf,rfl⟩ := hx
  obtain ⟨hg,rfl⟩ := hz
  exact classes_eq.mpr hj

theorem At.exists {f : Map} (hf : Good u f) : ∃ x, At u f x :=
  ⟨_,hf,rfl⟩

theorem At.good {f : Map} {x : Classes u} (h : At u f x) : Good u f := h.choose

theorem At.transport {f g : Map} {x : Classes u} (hx : At u f x) (h : Joined u f g) :
    At u g x := by
  obtain ⟨hf,rfl⟩ := hx
  obtain ⟨G,H,h0,h1⟩ := h
  have hg : Good u g := h1 ▸ H.good 1
  exact ⟨hg,classes_eq.mpr (Joined.symm ⟨G,H,h0,h1⟩)⟩

/-- The value of a map on a nonsingular slice in a punctured or
unpunctured target is constant on every regular interval free of events. -/
theorem same_class (hr : Regular F) (hu : ∀ r x, F r x ∈ u) (hab : a ≤ b)
    (hh : times F a b = ∅) {x z : Classes u}
    (ha : At u (F a) x) (hb : At u (F b) z) : x = z := by
  apply ha.unique hb
  apply hr.free_interval hu hab
  intro r h
  by_contra hbad
  have i : r ∈ times F a b := ⟨h,hbad⟩
  rw [hh] at i
  exact i.elim

/-- Arbitrarily small symmetric windows isolate the crossing. -/
theorem Ordinary.window (ho : Ordinary F t y p A) (h : Regular F)
    (ha : a < t) (hb : t < b) :
    ∀ᶠ L in 𝓝[>] (0:ℝ),
      0 < SphereQ.window L ∧ a < t - SphereQ.window L ∧ t + SphereQ.window L < b ∧
      ∀ s ∈ Icc (t - SphereQ.window L) (t + SphereQ.window L), s ≠ t → Free (F s) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (ho.isolated h)
  have h0 : Tendsto SphereQ.window (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous SphereQ.window :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa [SphereQ.window] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    h0.eventually (gt_mem_nhds (sub_pos.mpr hb)),h0.eventually (gt_mem_nhds hr)]
    with L hL h1 h2 h3
  change 0 < L at hL
  refine ⟨by unfold SphereQ.window;positivity,by linarith,by linarith,?_⟩
  intro s hs
  apply hh
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1,hs.2]

/-- Choose the final event, preserving any property of all sufficiently
small local scales. This lemma handles equality of the exact counts
including the initial and terminal slices. -/
theorem last_event {Q : ℝ → Prop} (h : Regular F) (ho : Ordinary F t y p A)
    (ht : t ∈ times F a b) (hf : Free (F a)) (hg : Free (F b))
    (hm : ∀ s ∈ times F a b, s ≤ t)
    (hq : ∀ᶠ L in 𝓝[>] (0:ℝ), Q L) :
    ∃ L, Q L ∧ a < t-window L ∧ t-window L < t ∧ t < t+window L ∧ t+window L < b ∧
      Free (F (t-window L)) ∧ Free (F (t+window L)) ∧
      times F a b = insert t (times F a (t-window L)) ∧
      times F (t+window L) b = ∅ := by
  have ha : a < t := lt_of_le_of_ne ht.1.1 fun e => ht.2 (e ▸ hf)
  have hb : t < b := lt_of_le_of_ne ht.1.2 fun e => ht.2 (e.symm ▸ hg)
  obtain ⟨L,hq,hw,h₁,h₂,h₃⟩ := (hq.and (ho.window h ha hb)).exists
  have hl : t-window L < t := sub_lt_self _ hw
  have hr : t < t+window L := lt_add_of_pos_right _ hw
  have hL := hl.trans hr
  refine ⟨L,hq,h₁,hl,hr,h₂,h₃ _ ⟨le_rfl,hL.le⟩ hl.ne,
    h₃ _ ⟨hL.le,le_rfl⟩ hr.ne',?_,?_⟩
  · ext s
    constructor
    · intro hs
      rcases eq_or_ne s t with hs'|hs'
      · exact .inl hs'
      right
      refine ⟨⟨hs.1.1,?_⟩,hs.2⟩
      by_contra! bad
      exact hs.2 (h₃ _ ⟨bad.le,(hm s hs).trans hr.le⟩ hs')
    · rintro (rfl|hs)
      · exact ht
      · exact ⟨⟨hs.1.1,by linarith [hs.1.2]⟩,hs.2⟩
  · apply eq_empty_of_forall_notMem
    intro s hs
    have hss : s ∈ times F a b := ⟨⟨by linarith [hs.1.1],hs.1.2⟩,hs.2⟩
    exact hr.not_ge (hs.1.1.trans (hm _ hss))

/-- Each edge denotes the two local endpoint classes in time order. -/
inductive Chain {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop where
  | nil (x : X) : Chain R 0 x x
  | step {n x y z} : Chain R n x y → R y z → Chain R (n+1) x z

/-- A relation using the actual insertion maps in physical coordinates.
The parameters and the chart must arise at an ordinary event. -/
def InsertionEdge (u : U) (x z : Classes u) : Prop :=
  ∃ (H : Movie) (t : ℝ) (y : Y) (q : Fin 4 → S) (A : World →L[ℝ] Levels),
    Regular H ∧ (∀ s b, H s b ∈ u) ∧ Ordinary H t y q A ∧
    ∃ (ε : Fin 3 → ℝ) (M : EventModel H t y q A ε) (L η : ℝ),
      0 < L ∧ widthOK L η ∧
      ChartMovie.Pasting.Chart (M.movie L) (M.coding L) M.a L ∧
      (∀ s X, MarkedDisks.normSq X ≤ (60*L)^2 → y + M.ψ (eventTime L s,X) ∈ u) ∧
      At u (endpoint M L η) x ∧ At u (H (t+window L)) z

/-- An edge relation can be tested on arbitrarily small, explicit
terminal insertions. In particular this applies to InsertionEdge itself. -/
def LocalRule (u : U) (F : Movie) (a b : ℝ) (R : Classes u → Classes u → Prop) :=
  ∀ t ∈ times F a b, ∃ (y : Y) (q : Fin 4 → S) (A : World →L[ℝ] Levels),
    Ordinary F t y q A ∧ ∃ (ε : Fin 3 → ℝ) (M : EventModel F t y q A ε),
      ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ η, widthOK L η ∧ ∀ x z,
        At u (endpoint M L η) x → At u (F (t+window L)) z → R x z

theorem geometric_rule (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    (ht : TransverseOn F a b) : LocalRule u F a b (InsertionEdge u) := by
  intro t hh
  obtain ⟨y,q,A,ho⟩ := ht t hh
  let ε := fun _ : Fin 3 => (1:ℝ)
  obtain ⟨M⟩ := ho.model h (ε:=ε) (fun _ => Or.inr rfl)
  refine ⟨y,q,A,ho,ε,M,?_⟩
  have hy : y ∈ u := ho.value 0 ▸ hF t (q 0)
  filter_upwards [self_mem_nhdsWithin,M.chart,restore_window M hu hy] with L hL hc hw
  change 0 < L at hL
  have he : widthOK L (L/2000000) := ⟨by positivity,by linarith⟩
  exact ⟨_,he,fun _ _ hx hz =>
    ⟨F,t,y,q,A,h,hF,ho,ε,M,L,_,hL,he,hc.1,hw,hx,hz⟩⟩

theorem LocalRule.mono {R : Classes u → Classes u → Prop} (h : LocalRule u F a b R)
    {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : LocalRule u F a' b' R :=
  fun t ht => h t ⟨⟨ha.trans ht.1.1,ht.1.2.trans hb⟩,ht.2⟩

theorem empty_right {L : ℝ} {t : ℝ} (ht : t ∈ times F a b) (hs : s ∈ Icc t b)
    (hnot : s ≠ t) (h : times F a b = insert t (times F a (t - window L)))
    (hL : 0 < L) : Free (F s) := by
  by_contra he
  have hm : s ∈ times F a b := ⟨⟨ht.1.1.trans hs.1,hs.2⟩,he⟩
  rw [h] at hm
  have hb := (mem_insert_iff.mp hm).resolve_left hnot
  have hp : 0 < window L := by unfold window; positivity
  linarith [hb.1.2,hs.1]

theorem chain_of_local {R : Classes u → Classes u → Prop} (h : Regular F)
    (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u) {x z : Classes u}
    (hab : a ≤ b) (ht : TransverseOn F a b) (hR : LocalRule u F a b R)
    (hx : At u (F a) x) (hz : At u (F b) z) : Chain R (times F a b).ncard x z := by
  generalize hn : (times F a b).ncard = n
  induction n generalizing b z with
  | zero =>
    have hempty := (ncard_eq_zero (ht.finite h)).mp hn
    exact (same_class h hF hab hempty hx hz) ▸ Chain.nil x
  | succ n ih =>
    have hs : (times F a b).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨t,hm,hmax⟩ := Set.exists_max_image _ id (ht.finite h) hs
    obtain ⟨y,q,A,ho,ε,M,hM⟩ := hR t hm
    have hy : y ∈ u := ho.value 0 ▸ hF t (q 0)
    obtain ⟨L,⟨hD,η,he,hp⟩,hl,hlt,hm',hr,h₁,h₂,hi,hnil⟩ :=
      last_event h ho hm hx.good.free hz.good.free hmax
        ((detour_properties h M hu hy hF).and hM)
    have hL : 0 < L := by linarith [he.1,he.2]
    have hltb := (hlt.trans hm').trans hr
    have ht' := ht.mono le_rfl hltb.le
    have hcount : (times F a (t-window L)).ncard = n := by
      have hne : t ∉ times F a (t-window L) := fun ht => hlt.not_ge ht.1.2
      rw [hi,ncard_insert_of_notMem hne (ht'.finite h)] at hn
      omega
    obtain ⟨w,hw⟩ := At.exists (u:=u) (f:=F (t-window L)) ⟨h.2 _,h₁,hF _⟩
    have hleft := ih hl.le ht' (hR.mono le_rfl hltb.le) hw hcount
    obtain ⟨hA,h0,h3,_⟩ := hD hL η he
    have eq₁ : At u (endpoint M L η) w := hw.transport (by
      rw [← h0,← h3];exact Joined.of_times hA _ _)
    have eq₂ : At u (F (t+window L)) z := hz.transport (Joined.symm
      (h.free_interval hF hr.le (by
        intro s hsj
        by_contra hb
        have hs' : s ∈ times F (t+window L) b := ⟨hsj,hb⟩
        rw [hnil] at hs'
        exact hs'.elim)))
    exact Chain.step hleft (hp _ _ eq₁ eq₂)

theorem count_insertions (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    {x z : Classes u} (hab : a ≤ b) (ht : TransverseOn F a b)
    (hx : At u (F a) x) (hz : At u (F b) z) :
    (times F a b).Finite ∧ Chain (InsertionEdge u) (times F a b).ncard x z :=
  ⟨ht.finite h,chain_of_local h hu hF hab ht (geometric_rule h hu hF ht) hx hz⟩

end SphereQ
end
#print axioms SphereQ.TransverseOn.finite
#print axioms SphereQ.chain_of_local
#print axioms SphereQ.count_insertions
