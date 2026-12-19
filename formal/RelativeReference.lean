import RelativeCap

/-!
# Conservation from boundary data alone

The fourth rim has two marked omissions, at the ends of a chord of
a reference spanning disk with the same initial boundary map. They
stay off all the moving rims. No common point of the four moving disks
is allowed. The interior of each disk can have self intersections.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {B : Set Pt} {D K : Domains} {F : TripleFilm} {U C : Set Params} {G : Params → Pt}
  {m : Plane → Pt} {p : Plane} {v x y : Pt} {b c ε : ℝ}

def Omitted (B : Set Pt) (U C : Set Params) (G : Params → Pt) (z : Pt) :=
  z ∉ B ∧ ∀ w ∈ C \ U, w.2 ∈ time → G w ≠ z

structure Reference (B : Set Pt) (U C : Set Params) (G : Params → Pt)
    (m : Plane → Pt) (p : Plane) (v : Pt) (b c : ℝ) : Prop where
  chord : Chord B (region U 0) (region C 0) m p v b c
  agrees : ∀ q ∈ region C 0 \ region U 0, slice G 0 q = m q
  bottom : Omitted B U C G (offset m p v b)
  top : Omitted B U C G (offset m p v c)

def Clear (B : Set Pt) (U : Set Params) (G : Params → Pt) (a : Pt) :=
  ∀ t ∈ time, a ∈ air B (region U t) (slice G t)

def flatFamily (U : Set Params) := region U 0 ×ˢ (univ : Set ℝ)
def flatDomain (C : Set Params) := region C 0 ×ˢ time
def restricted (C : Set Params) := C ∩ Prod.snd ⁻¹' time

theorem Omitted.miss (h : Omitted B U C G x) (hG : Film B U C G) :
    x ∉ G '' restricted C := by
  rintro ⟨z,⟨hz,ht⟩,rfl⟩
  exact h.2 z ⟨hz,fun hu => h.1 (hG.inside _ hu ht)⟩ ht rfl

theorem Film.near_air (h : Film B U C G) (hx : x ∉ G '' restricted C) :
    ∀ᶠ y in 𝓝 x, y ∈ B → Clear B U G y := by
  have hc : IsCompact (restricted C) := h.compact.inter_right (isClosed_Icc.preimage continuous_snd)
  have ho := (hc.image_of_continuousOn (h.on_closed.mono inter_subset_left)).isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds hx] with y hy hB t ht
  refine ⟨hB,?_⟩
  rintro ⟨q,hq,he⟩
  exact hy ⟨(q,t),⟨h.sub _ hq ht,ht⟩,he⟩

theorem Reference.film (w : Reference B U C G m p v b c) (hG : Film B U C G) (hb : Room B) :
    Film B (flatFamily U) (flatDomain C) (blend m (slice G 0)) :=
  (hG.at_time (t := 0) ⟨le_rfl,zero_le_one⟩).blend_film hb w.chord.toSheet w.agrees

theorem Reference.near (w : Reference B U C G m p v b c) (hG : Film B U C G) (hb : Room B)
    (hx : Omitted B U C G x) :
    ∀ᶠ y in 𝓝 x, y ∈ B → Clear B U G y ∧
      Clear B (flatFamily U) (blend m (slice G 0)) y := by
  have h₀ := hG.at_time (t := 0) ⟨le_rfl,zero_le_one⟩
  have ho : x ∉ slice G 0 '' region C 0 := by
    rintro ⟨q,hq,he⟩
    exact hx.miss hG ⟨(q,0),⟨hq,le_rfl,zero_le_one⟩,he⟩
  have hn : x ∉ blend m (slice G 0) '' restricted (flatDomain C) :=
    fun h' => h₀.blend_avoids hb w.chord.toSheet w.agrees hx.1 ho
      (image_mono inter_subset_left h')
  filter_upwards [hG.near_air (hx.miss hG),(w.film hG hb).near_air hn] with y hy hy' hB
  exact ⟨hy hB,hy' hB⟩

theorem Reference.points (w : Reference B U C G m p v b c) (hG : Film B U C G) (hb : Room B) :
    ∃ x y, Clear B U G x ∧ Clear B U G y ∧
      Clear B (flatFamily U) (blend m (slice G 0)) x ∧
      Clear B (flatFamily U) (blend m (slice G 0)) y ∧
      Walk B (region U 0) m x y (sgn (pairing (normal4 m p) v)) := by
  have hc : Continuous (offset m p v) := continuous_const.add (continuous_id.smul continuous_const)
  have hs := ((hc.tendsto c).eventually (w.near hG hb w.top)).filter_mono
    (nhdsWithin_le_nhds (s := Iio c))
  have ht := ((hc.tendsto b).eventually (w.near hG hb w.bottom)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi b))
  obtain ⟨s,hx,hs'⟩ := (hs.and (show ∀ᶠ t in 𝓝[<] c, t ∈ Ioo 0 c from
    Ioo_mem_nhdsLT w.chord.pos)).exists
  obtain ⟨t,hy,ht'⟩ := (ht.and (show ∀ᶠ t in 𝓝[>] b, t ∈ Ioo b 0 from
    Ioo_mem_nhdsGT w.chord.neg)).exists
  obtain ⟨h₁,h₂⟩ := hx (w.chord.segment s ⟨w.chord.neg.trans hs'.1,hs'.2⟩)
  obtain ⟨h₃,h₄⟩ := hy (w.chord.segment t ⟨ht'.1,ht'.2.trans w.chord.pos⟩)
  exact ⟨_,_,h₁,h₃,h₂,h₄,w.chord.walk hb hs' ht'⟩

theorem sign_pair {s t : ℝ} (hs : MarkedAdditional.Signs s) (ht : MarkedAdditional.Signs t) :
    s = t ∨ s = -t := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num

theorem Reference.sides (w : Reference B U C G m p v b c) (hG : Film B U C G) (hb : Room B)
    (h₀ : Embedded B (region U 0) (region C 0) (slice G 0))
    (h₁ : Embedded B (region U 1) (region C 1) (slice G 1))
    (hd : (region U 1).Nonempty) (hε : MarkedAdditional.Signs ε) :
    ∃ a, Clear B U G a ∧ Side B (region U 0) (slice G 0) (-ε) a ∧
      Side B (region U 1) (slice G 1) (-ε) a := by
  obtain ⟨x,y,hx,hy,hx',hy',hw⟩ := w.points hG hb
  have hS : Embedded B (region (flatFamily U) 1) (region (flatDomain C) 1)
      (slice (blend m (slice G 0)) 1) := by
    have hC : region (flatDomain C) 1 = region C 0 := by ext; simp [flatDomain,region,time]
    rw [flatFamily,blend_region,hC,blend_finish]
    exact h₀
  have hn : (region (flatFamily U) 1).Nonempty := by
    rw [flatFamily,blend_region]
    exact ⟨p,w.chord.source⟩
  have hw' : Walk B (region (flatFamily U) 0) (slice (blend m (slice G 0)) 0)
      x y (sgn (pairing (normal4 m p) v)) := by
    rw [flatFamily,blend_region,blend_start]
    exact hw
  have hne := sign_ne w.chord.transverse
  have ht := (w.film hG hb).transfer hb hS hn hx' hy' hw' hne
  rw [flatFamily,blend_region,blend_finish] at ht
  obtain ⟨hw₀,hx₀,hy₀⟩ := ht
  obtain ⟨_,hx₁,hy₁⟩ := hG.transfer hb h₁ hd hx hy hw₀ hne
  rcases sign_pair hε hx₀.sign with h|h
  · rw [h]
    exact ⟨y,hy,hy₀,hy₁⟩
  rw [h,neg_neg]
  exact ⟨x,hx,hx₀,hx₁⟩

theorem Motion.relative (h : Motion B D K F U C G)
    (w : Reference B U C G m p v b c)
    (h₀ : BoundaryEnd B D F U C G 0) (h₁ : BoundaryEnd B D F U C G 1)
    (hd : (region U 1).Nonempty)
    {e : Fin 3 → ℝ} (he : ∀ i, e i ≠ 0) (hε : MarkedAdditional.Signs ε) :
    W B D F U G e ε 0 = W B D F U G e ε 1 := by
  obtain ⟨a,ha,hx,hy⟩ := w.sides h.last h.room h₀.fourth h₁.fourth hd hε
  exact h.invariant h₀ h₁ he ha hx hy

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Motion.relative
