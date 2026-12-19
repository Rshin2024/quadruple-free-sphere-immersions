import RelativePlate

/-!
# The two sides of the fourth disk

Every point off a connected proper embedded disk can be joined to
one end of a short transverse segment. We propagate this assertion
first along the disk, using the two halves of each flat chart, then
through the ambient ball. Conservation of signed intersections
already showed that the two ends cannot be joined to each other.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

private theorem propagate {E : Type} [TopologicalSpace E] {S : Set E} {P : E → Prop}
    (hc : IsPreconnected S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → (P x ↔ P y))
    {a : E} (ha : a ∈ S) (hp : P a) : ∀ x ∈ S, P x := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  let T := {x : S | P x}
  have hn (x : S) : ∀ᶠ y : S in 𝓝 x, P x ↔ P y :=
    ((continuous_subtype_val.tendsto x).eventually (h x x.property)).mono
      fun y hy => hy y.property
  have ht : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      filter_upwards [hn x] with y hy
      exact fun h' => hx (hy.mpr h')
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hn x] with y hy
    exact hy.mp hx
  exact fun x hx => (show (⟨x,hx⟩ : S) ∈ T by
    rw [ht.eq_univ ⟨⟨a,ha⟩,hp⟩];exact mem_univ _)

def reached (U : Set Pt) (x y z : Pt) := JoinedIn U z x ∨ JoinedIn U z y

def nearBoth (U : Set Pt) (x y z : Pt) :=
  ∀ᶠ w in 𝓝 z, w ∈ U → reached U x y w

variable {B d' : Set Pt} {d k : Set Plane} {g : Plane → Pt}
  {p q : Plane} {x y v : Pt} {r t : ℝ}

theorem reached.via {a b : Pt} (h : reached d' x y b) (hj : JoinedIn d' a b) :
    reached d' x y a := h.imp (fun hh => hj.trans hh) (fun hh => hj.trans hh)

theorem Plate.join (h : Plate B d g p v r) (hg : Sheet B d k g) {J : Set ℝ}
    (hc : Convex ℝ J) (hs : J ⊆ Ioo (-r) r) (hz : 0 ∉ J)
    {z w : TestPoint} (h₁ : z ∈ ball p r ×ˢ J) (h₂ : w ∈ ball p r ×ˢ J) :
    JoinedIn (air B d g) (lift g v z) (lift g v w) := by
  have hj := (((convex_ball _ _).prod hc).isPathConnected ⟨z,h₁⟩).joinedIn _ h₁ _ h₂
  have hg' : ContinuousOn (lift g v) (ball p r ×ˢ J) :=
    (hg.smooth.continuousOn.comp continuousOn_fst (fun _ h' => h.sub h'.1)).add
      (continuousOn_snd.smul continuousOn_const)
  refine (hj.map_continuousOn hg').mono ?_
  rintro _ ⟨u,hu,rfl⟩
  have h₀ : u ∈ box p r := ⟨hu.1,hs hu.2⟩
  refine ⟨h.inside h₀,?_⟩
  rintro ⟨u',hu',he⟩
  exact hz ((h.unique _ h₀ _ hu' he).2 ▸ hu.2)

theorem Plate.cover (h : Plate B d g p v r) (hg : Sheet B d k g) (hq : q ∈ ball p r)
    (hplus : ∃ s ∈ Ioo 0 r, reached (air B d g) x y (offset g q v s))
    (hminus : ∃ s ∈ Ioo (-r) 0, reached (air B d g) x y (offset g q v s)) :
    nearBoth (air B d g) x y (g p) := by
  filter_upwards [h.around] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  intro hu
  have hn : w.2 ≠ 0 := by
    intro he
    apply hu.2
    exact ⟨w.1,h.sub hw.1,by simp [lift,offset,he]⟩
  rcases hn.lt_or_gt with hn|hn
  · obtain ⟨s,hs,h'⟩ := hminus
    apply h'.via
    exact h.join hg (convex_Ioo (-r) 0) (Ioo_subset_Ioo le_rfl h.pos.le) (by simp)
      (z := w) (w := (q,s)) ⟨hw.1,hw.2.1,hn⟩ ⟨hq,hs⟩
  obtain ⟨s,hs,h'⟩ := hplus
  apply h'.via
  exact h.join hg (convex_Ioo 0 r) (Ioo_subset_Ioo (neg_nonpos.mpr h.pos.le) le_rfl)
    (by simp) (z := w) (w := (q,s)) ⟨hw.1,hn,hw.2.2⟩ ⟨hq,hs⟩

theorem Plate.propagate (h : Plate B d g p v r) (hg : Sheet B d k g)
    (hq : q ∈ ball p r) (he : nearBoth (air B d g) x y (g q)) :
    nearBoth (air B d g) x y (g p) := by
  have hc : Continuous (offset g q v) := continuous_const.add (continuous_id.smul continuous_const)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), offset g q v t ∈ air B d g →
      reached (air B d g) x y (offset g q v t) :=
    (hc.tendsto 0).eventually (by simpa [offset,nearBoth] using he)
  have hu (s) (hs : s ∈ Ioo (-r) r) (hz : s ≠ 0) : offset g q v s ∈ air B d g := by
    have h' : (q,s) ∈ box p r := ⟨hq,hs⟩
    refine ⟨h.inside h',?_⟩
    rintro ⟨w,hw,he'⟩
    exact hz (h.unique (q,s) h' w hw he').2
  apply h.cover hg hq
  · obtain ⟨s,hs,hr⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r from Ioo_mem_nhdsGT h.pos)).exists
    exact ⟨s,hr,hs (hu s ⟨(neg_lt_zero.mpr h.pos).trans hr.1,hr.2⟩ hr.1.ne')⟩
  obtain ⟨s,hs,hr⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo (-r) 0 from
      Ioo_mem_nhdsLT (neg_lt_zero.mpr h.pos))).exists
  exact ⟨s,hr,hs (hu s ⟨hr.1,hr.2.trans h.pos⟩ hr.2.ne)⟩

theorem Bridge.shorter (h : Bridge B d g p v r) (ht : t ∈ Ioc 0 r) :
    JoinedIn (air B d g) (offset g p v t) (offset g p v r) := by
  have hc : Continuous (offset g p v) := continuous_const.add (continuous_id.smul continuous_const)
  have hj := ((convex_Ioc (0:ℝ) r).isPathConnected ⟨_,ht⟩).joinedIn _ ht r ⟨h.pos,le_rfl⟩
  refine (hj.map hc).mono ?_
  rintro _ ⟨s,hs,rfl⟩
  exact h.clear ⟨(neg_nonpos.mpr h.pos.le).trans hs.1.le,hs.2⟩ hs.1.ne'

theorem Bridge.near (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B) :
    nearBoth (air B d g) (offset g p v r) (offset g p v (-r)) (g p) := by
  obtain ⟨u,hu⟩ := hg.toSheet.plate hb h.source (fun _ hq => hg.inj hq h.source) h.transverse
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hu.pos h.pos)
  have h₁ := lt_of_lt_of_le hs' (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hs' (min_le_right _ _)
  refine hu.cover hg.toSheet (mem_ball_self hu.pos) ⟨s,⟨hs,h₁⟩,.inl (h.shorter ⟨hs,h₂.le⟩)⟩
    ⟨-s,⟨neg_lt_neg h₁,neg_lt_zero.mpr hs⟩,.inr ?_⟩
  simpa only [offset_neg] using h.reverse.shorter (t := s) ⟨hs,h₂.le⟩

private theorem all_near (hg : Embedded B d k g) (hb : Room B) (hp : p ∈ d)
    (hz : nearBoth (air B d g) x y (g p)) :
    ∀ q ∈ d, nearBoth (air B d g) x y (g q) := by
  apply propagate (P := fun u => nearBoth (air B d g) x y (g u)) hg.connected _ hp hz
  intro u hu
  obtain ⟨r,hr⟩ := hg.plate hb hu
  by_cases h : nearBoth (air B d g) x y (g u)
  · have hc := (hg.smooth.contDiffAt (hg.opened.mem_nhds hu)).continuousAt
    have hn : ∀ᶠ w in 𝓝 (g u), nearBoth (air B d g) x y w :=
      Filter.Eventually.eventually_nhds h
    filter_upwards [hc.eventually hn] with w hw
    exact fun _ => iff_of_true h hw
  filter_upwards [ball_mem_nhds u hr.pos] with w hw
  exact fun _ => iff_of_false h (fun he => h (hr.propagate hg.toSheet hw he))

theorem Bridge.covers (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B)
    {z : Pt} (hz : z ∈ air B d g) :
    JoinedIn (air B d g) z (offset g p v r) ∨ JoinedIn (air B d g) z (offset g p v (-r)) := by
  let U := air B d g
  let a := offset g p v r
  let b := offset g p v (-r)
  let P := fun w => w ∈ U → reached U a b w
  have hc (w) (_hw : w ∈ B) : ∀ᶠ u in 𝓝 w, u ∈ B → (P w ↔ P u) := by
    by_cases hd : w ∈ g '' d
    · obtain ⟨q,hq,rfl⟩ := hd
      have he : ∀ᶠ u in 𝓝 (g q), P u := all_near hg hb h.source (h.near hg hb) q hq
      exact he.mono fun _ hu _ => iff_of_true he.self_of_nhds hu
    have hm : w ∈ U := ⟨_hw,hd⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hg.toSheet.air_open hb).mem_nhds hm)
    filter_upwards [ball_mem_nhds w hδ] with u hu
    have hj : JoinedIn U w u :=
      JoinedIn.of_segment_subset (((convex_ball _ _).segment_subset (mem_ball_self hδ) hu).trans hball)
    exact fun _ => ⟨fun hw _ => (hw hm).via hj.symm,fun hv _ => (hv (hball hu)).via hj⟩
  have hi : P a := fun _ => .inl (JoinedIn.refl h.plus)
  exact propagate hb.convex.isPreconnected hc h.plus.1 hi z hz.1 hz

theorem Bridge.compatible (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B)
    {w : Pt} (h' : Bridge B d g q w t)
    (he : sgn (pairing (normal4 g p) v) = sgn (pairing (normal4 g q) w)) :
    JoinedIn (air B d g) (offset g p v r) (offset g q w t) := by
  rcases h'.covers hg hb h.plus with hy|hy
  · exact hy
  exfalso
  rcases h'.covers hg hb h.minus with hz|hz
  · have ht := h.walk hg.toSheet hb (JoinedIn.refl h.plus) (JoinedIn.refl h.minus)
    have hs := h'.reverse.walk hg.toSheet hb (x := offset g p v r) (a := offset g p v (-r))
      (by simpa only [offset_neg] using hy) (by simpa only [offset_neg,neg_neg] using hz)
    have hn := Walk.unique hg.toSheet hb h.plus h.minus ht hs
    rw [pairing_neg,sgn_neg,← he] at hn
    exact sign_ne h.transverse (by linarith)
  exact h.separated hg.toSheet hb (hy.trans hz.symm)

theorem Bridge.other (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B)
    {z : Pt} (hz : z ∈ air B d g) :
    JoinedIn (air B d g) z (offset g p v (-r)) ↔
      ¬ JoinedIn (air B d g) z (offset g p v r) :=
  ⟨fun hu hv => h.separated hg.toSheet hb (hv.symm.trans hu),
    fun hn => (h.covers hg hb hz).resolve_left hn⟩

end SphereQ.Relative
end
