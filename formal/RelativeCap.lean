import RelativeWeight

/-!
# Finding a common reference point from the rim

A chord through a flat spanning disk has opposite ends in the two
open caps on the boundary sphere. Straight interpolation to the
given initial fourth disk preserves the rim and keeps all interior
points in the open ball. Compactness gives two common reference
points just inside the caps, avoiding this interpolation and the
whole disk movie. Comparing the one-root path count first across
the interpolation and then across time identifies their sides at
both embedded ends.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {B : Set Pt} {d k : Set Plane} {g m : Plane → Pt} {p : Plane}
  {x a v : Pt} {r b c ε : ℝ} {D K : Set Params} {G : Params → Pt}

theorem Embedded.walk_exists (hg : Embedded B d k g) (hb : Room B) (hd : d.Nonempty)
    (hx : x ∈ air B d g) (ha : a ∈ air B d g) :
    ∃ n, Walk B d g x a n ∧
      (n ≠ 0 → Side B d g n x ∧ Side B d g (-n) a) := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨v,r,h,he⟩ := hg.exists_bridge hb hp (show MarkedAdditional.Signs 1 from .inr rfl)
  by_cases hj : JoinedIn (air B d g) x a
  · exact ⟨0,Walk.free hg.toSheet hb hj,fun hn => (hn rfl).elim⟩
  rcases h.covers hg hb hx with h₁|h₁
  · rcases h.covers hg hb ha with h₂|h₂
    · exact (hj (h₁.trans h₂.symm)).elim
    · exact ⟨_,h.walk hg.toSheet hb h₁ h₂,fun _ =>
        ⟨h.plus_side.move h₁,h.minus_side.move h₂⟩⟩
  rcases h.covers hg hb ha with h₂|h₂
  · have h' := h.reverse.walk hg.toSheet hb (x := x) (a := a)
      (by simpa only [offset_neg] using h₁) (by simpa only [offset_neg,neg_neg] using h₂)
    exact ⟨_,h',fun _ => by
      rw [pairing_neg,sgn_neg,neg_neg]
      exact ⟨h.minus_side.move h₁,h.plus_side.move h₂⟩⟩
  exact (hj (h₁.trans h₂.symm)).elim

theorem Film.transfer (h : Film B D K G) (hb : Room B)
    (he : Embedded B (region D 1) (region K 1) (slice G 1)) (hd : (region D 1).Nonempty)
    (hx : ∀ t ∈ time, x ∈ air B (region D t) (slice G t))
    (ha : ∀ t ∈ time, a ∈ air B (region D t) (slice G t))
    (hw : Walk B (region D 0) (slice G 0) x a ε) (hn : ε ≠ 0) :
    Walk B (region D 1) (slice G 1) x a ε ∧
    Side B (region D 1) (slice G 1) ε x ∧ Side B (region D 1) (slice G 1) (-ε) a := by
  obtain ⟨n,h₁,hs⟩ := he.walk_exists hb hd (hx 1 ⟨zero_le_one,le_rfl⟩)
    (ha 1 ⟨zero_le_one,le_rfl⟩)
  have heq := h.path_count hb (c := fun _ => x) contDiff_const hx ha hw h₁
  exact heq.symm ▸ (show Walk B (region D 1) (slice G 1) x a n ∧
    Side B (region D 1) (slice G 1) n x ∧ Side B (region D 1) (slice G 1) (-n) a
    from ⟨h₁,hs (heq ▸ hn)⟩)

def blend (m g : Plane → Pt) (z : Params) := line (m z.1) (g z.1) z.2

theorem blend_start (m g : Plane → Pt) : slice (blend m g) 0 = m :=
  by funext p; simp [slice,blend,line]

theorem blend_finish (m g : Plane → Pt) : slice (blend m g) 1 = g :=
  by funext p; simp [slice,blend,line]

theorem blend_region (d : Set Plane) (t : ℝ) : region (d ×ˢ (univ : Set ℝ)) t = d :=
  by ext; simp [region]

theorem Sheet.blend_film (hg : Sheet B d k g) (hb : Room B) (hm : Sheet B d k m)
    (hr : ∀ p ∈ k \ d, g p = m p) :
    Film B (d ×ˢ univ) (k ×ˢ time) (blend m g) := by
  have hs (f : Plane → Pt) (h : Sheet B d k f) :
      ContDiffOn ℝ ∞ (fun z : Params => f z.1) (d ×ˢ univ) :=
    h.smooth.comp contDiffOn_fst (fun _ hz => hz.1)
  have hc (f : Plane → Pt) (h : Sheet B d k f) :
      ContinuousOn (fun z : Params => f z.1) (k ×ˢ time) :=
    h.on_closed.comp continuousOn_fst (fun _ hz => hz.1)
  refine ⟨hg.opened.prod isOpen_univ,hg.compact.prod isCompact_Icc,
    (hs m hm).add (contDiffOn_snd.smul ((hs g hg).sub (hs m hm))),
    (hc m hm).add (continuousOn_snd.smul ((hc g hg).sub (hc m hm))),
    fun _ hz ht => ⟨hg.sub hz.1,ht⟩,fun _ hz ht =>
      hb.convex.add_smul_sub_mem (hm.inside hz.1) (hg.inside hz.1) ht,?_⟩
  intro z hz _ hx
  refine ⟨?_,mem_univ _⟩
  by_contra hn
  have he := hr z.1 ⟨hz.1,hn⟩
  exact hn (hm.proper _ hz.1 (by simpa [blend,line,he] using hx))

theorem Sheet.blend_avoids (hg : Sheet B d k g) (hb : Room B) (hm : Sheet B d k m)
    (hr : ∀ p ∈ k \ d, g p = m p) (hx : x ∉ B) (ho : x ∉ g '' k) :
    x ∉ blend m g '' (k ×ˢ time) := by
  rintro ⟨z,hz,rfl⟩
  by_cases hp : z.1 ∈ d
  · exact hx ((hg.blend_film hb hm hr).inside z ⟨hp,mem_univ _⟩ hz.2)
  exact ho ⟨z.1,hz.1,by simp [blend,line,hr z.1 ⟨hz.1,hp⟩]⟩

structure Chord (B : Set Pt) (d k : Set Plane) (m : Plane → Pt)
    (p : Plane) (v : Pt) (b c : ℝ) : Prop extends Sheet B d k m where
  source : p ∈ d
  transverse : pairing (normal4 m p) v ≠ 0
  neg : b < 0
  pos : 0 < c
  segment : ∀ s ∈ Ioo b c, offset m p v s ∈ B
  unique : ∀ q ∈ d, ∀ t, m q = offset m p v t → q = p ∧ t = 0

theorem Chord.walk (h : Chord B d k m p v b c) (hb : Room B)
    {s t : ℝ} (hs : s ∈ Ioo 0 c) (ht : t ∈ Ioo b 0) :
    Walk B d m (offset m p v s) (offset m p v t) (sgn (pairing (normal4 m p) v)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs.1 (neg_pos.mpr ht.2))
  have h₁ := lt_of_lt_of_le hr' (min_le_left _ _)
  have h₂ := lt_of_lt_of_le hr' (min_le_right _ _)
  have hh : Bridge B d m p v r := by
    refine ⟨h.source,h.transverse,hr,?_,fun q hq u _ => h.unique q hq u⟩
    exact fun u hu => h.segment u ⟨by linarith [hu.1,ht.1],by linarith [hu.2,hs.2]⟩
  have hj (J : Set ℝ) (hc : Convex ℝ J) (hJ : J ⊆ Ioo b c) (h0 : 0 ∉ J)
      (u l : ℝ) (hu : u ∈ J) (hl : l ∈ J) :
      JoinedIn (air B d m) (offset m p v u) (offset m p v l) := by
    have H := (hc.isPathConnected ⟨u,hu⟩).joinedIn u hu l hl
    have hL : Continuous (offset m p v) := continuous_const.add (continuous_id.smul continuous_const)
    refine (H.map hL).mono ?_
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨h.segment w (hJ hw),?_⟩
    rintro ⟨q,hq,he⟩
    exact h0 ((h.unique q hq w he).2 ▸ hw)
  exact hh.walk h.toSheet hb
    (hj _ (convex_Ioo 0 c) (Ioo_subset_Ioo h.neg.le le_rfl) (by simp) s r
      hs ⟨hr,h₁.trans hs.2⟩)
    (hj _ (convex_Ioo b 0) (Ioo_subset_Ioo le_rfl h.pos.le) (by simp) t (-r)
      ht ⟨by linarith [ht.1],neg_lt_zero.mpr hr⟩)

end SphereQ.Relative
end
