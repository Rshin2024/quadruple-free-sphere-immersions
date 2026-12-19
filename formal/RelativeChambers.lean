import RelativeSides

/-!
# Intrinsic side and its path count

A sign chooses one of the two orientations of the fourth parameter
disk. Membership in the chosen side means path access in the complement
to a short transversal with that sign. For a proper embedded disk this
definition is independent of its witness and partitions the complement
into exactly its two path components.
-/

noncomputable section
open Set Filter Function MarkedLabels MarkedDisks MarkedAdditional
open scoped ContDiff Topology
namespace SphereQ.Relative

def Side (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (ε : ℝ) (x : Pt) :=
  ∃ p v r, Bridge B d g p v r ∧ sgn (pairing (normal4 g p) v) = ε ∧
    JoinedIn (air B d g) x (offset g p v r)

open Classical in
def indicator (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (ε : ℝ) (x : Pt) : ℝ :=
  if Side B d g ε x then 1 else 0

variable {B : Set Pt} {d k : Set Plane} {g : Plane → Pt}
  {p : Plane} {x a v : Pt} {r ε : ℝ}

theorem Side.sign (h : Side B d g ε x) : Signs ε := by
  obtain ⟨p,v,r,h,rfl,_⟩ := h
  rcases h.transverse.lt_or_gt with hp|hp
  · left; simp [sgn,hp]
  right; simp [sgn,hp,hp.not_gt]

theorem Side.mem (h : Side B d g ε x) : x ∈ air B d g := by
  obtain ⟨_,_,_,_,_,hx⟩ := h
  obtain ⟨γ,hγ⟩ := hx
  simpa using hγ 0

theorem Side.move (h : Side B d g ε x) (ha : JoinedIn (air B d g) a x) : Side B d g ε a := by
  obtain ⟨p,v,r,hg,he,hx⟩ := h
  exact ⟨p,v,r,hg,he,ha.trans hx⟩

theorem Bridge.plus_side (h : Bridge B d g p v r) :
    Side B d g (sgn (pairing (normal4 g p) v)) (offset g p v r) :=
  ⟨p,v,r,h,rfl,JoinedIn.refl h.plus⟩

theorem Bridge.minus_side (h : Bridge B d g p v r) :
    Side B d g (-sgn (pairing (normal4 g p) v)) (offset g p v (-r)) := by
  simpa only [pairing_neg,sgn_neg,offset_neg] using h.reverse.plus_side

theorem Bridge.access (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B) :
    Side B d g (sgn (pairing (normal4 g p) v)) x ↔
      JoinedIn (air B d g) x (offset g p v r) := by
  refine ⟨?_,h.plus_side.move⟩
  rintro ⟨q,w,s,h',he,hx⟩
  exact hx.trans (h'.compatible hg hb h he)

theorem Bridge.access_negative (h : Bridge B d g p v r) (hg : Embedded B d k g) (hb : Room B) :
    Side B d g (-sgn (pairing (normal4 g p) v)) x ↔
      JoinedIn (air B d g) x (offset g p v (-r)) := by
  simpa only [pairing_neg,sgn_neg,offset_neg] using h.reverse.access (x := x) hg hb

theorem Side.connected (hg : Embedded B d k g) (hb : Room B)
    (hx : Side B d g ε x) (ha : Side B d g ε a) : JoinedIn (air B d g) x a := by
  obtain ⟨p,v,r,h,rfl,ht⟩ := hx
  exact ht.trans ((h.access hg hb).mp ha).symm

theorem Embedded.exists_bridge (hg : Embedded B d k g) (hb : Room B)
    (hp : p ∈ d) (he : Signs ε) :
    ∃ v r, Bridge B d g p v r ∧ sgn (pairing (normal4 g p) v) = ε := by
  obtain ⟨r,hr⟩ := hg.plate hb hp
  have hs := pairing_self _ (hg.normal_ne hp)
  have h := hr.bridge hs.ne' (t := r/2) ⟨half_pos hr.pos,half_lt_self hr.pos⟩
  rcases he with rfl|rfl
  · exact ⟨_,_,h.reverse,by simp [pairing_neg,sgn,hs]⟩
  · exact ⟨_,_,h,by simp [sgn,hs,hs.not_gt]⟩

theorem Embedded.two_sides (hg : Embedded B d k g) (hb : Room B)
    (hd : d.Nonempty) (he : Signs ε) (hx : x ∈ air B d g) :
    Side B d g (-ε) x ↔ ¬ Side B d g ε x := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨v,r,h,rfl⟩ := hg.exists_bridge hb hp he
  rw [h.access_negative hg hb,h.access hg hb]
  exact h.other hg hb hx

theorem Embedded.walk (hg : Embedded B d k g) (hb : Room B) (ha : Side B d g (-ε) a)
    (hx : x ∈ air B d g) : Walk B d g x a (ε * indicator B d g ε x) := by
  classical
  obtain ⟨p,v,r,h,he,ht⟩ := ha
  have he' : sgn (pairing (normal4 g p) (-v)) = ε := by rw [pairing_neg,sgn_neg,he,neg_neg]
  unfold indicator
  by_cases hs : Side B d g ε x
  · rw [if_pos hs,mul_one,← he']
    exact h.reverse.walk hg.toSheet hb
      ((h.reverse.access hg hb).mp (he'.symm ▸ hs)) (by simpa only [offset_neg,neg_neg] using ht)
  rw [if_neg hs,mul_zero]
  have hn : JoinedIn (air B d g) x (offset g p v r) := by
    rcases h.covers hg hb hx with hx'|hx'
    · exact hx'
    · exact (hs (by simpa only [he,neg_neg] using h.minus_side.move hx')).elim
  exact Walk.free hg.toSheet hb (hn.trans ht.symm)

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Embedded.walk
