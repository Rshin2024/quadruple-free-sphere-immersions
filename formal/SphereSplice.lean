import SphereParity

/-! # Replacing an initial interval while keeping the last event unchanged -/
noncomputable section
open Set Function Filter Metric ChartMovie ChartMovie.Crossing
open scoped ContDiff Topology Manifold
namespace SphereQ

variable {F G H : Movie} {t a b s : ℝ} {y : Y} {p : Fin 4 → S}
  {A : World →L[ℝ] Levels}

theorem Ordinary.congr_germ (h : Ordinary F t y p A) (he : G =ᶠ[𝓝 t] F) :
    Ordinary G t y p A := by
  have e := he.eq_of_nhds
  refine ⟨h.distinct,by rw [e];exact h.value,by rw [e];exact h.full,
    by rw [e];exact h.other,?_,h.independent,h.triples⟩
  intro i v
  have h0 : Tendsto (fun z : Patch => t+z.1) (𝓝 0) (𝓝 t) := by
    simpa [Pi.add_def] using (continuous_const.add continuous_fst :
      Continuous (fun z : Patch => t+z.1)).tendsto 0
  have h1 : traceMap (onPatch (based G t y) (param (p i))) =ᶠ[𝓝 0]
      traceMap (onPatch (based F t y) (param (p i))) := by
    filter_upwards [h0.eventually he] with z hz
    simp only [traceMap,onPatch,based,hz]
  rw [h1.fderiv_eq]
  exact h.normal i v

def release (a b s : ℝ) := a + Real.smoothTransition ((s-a)/(b-a)) * (s-a)

theorem release_smooth (a b : ℝ) : ContDiff ℝ ∞ (release a b) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

theorem release_left (hab : a < b) (hs : s ≤ a) : release a b s = a := by
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hab.le)
  simp [release,Real.smoothTransition.zero_of_nonpos hn]

theorem release_right (hab : a < b) (hs : b ≤ s) : release a b s = s := by
  have hn : 1 ≤ (s-a)/(b-a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [release,Real.smoothTransition.one_of_one_le hn]
  ring

theorem release_between (b : ℝ) (hs : a ≤ s) : release a b s ∈ Icc a s := by
  have h0 := Real.smoothTransition.nonneg ((s-a)/(b-a))
  have h1 := Real.smoothTransition.le_one ((s-a)/(b-a))
  unfold release
  constructor <;> nlinarith

def splice (F H : Movie) (a b s : ℝ) : Map :=
  if s ≤ a then H (Real.smoothTransition (2*s/a)) else F (release a b s)

theorem splice_right (ha : 0 < a) (hab : a < b) (he : H 1 = F a) (hs : a/2 < s) :
    splice F H a b s = F (release a b s) := by
  unfold splice
  split
  · rename_i h
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr (by linarith)),
      he,release_left hab h]
  rfl

theorem splice_event (hab : a < b) (hs : b ≤ s) (F H : Movie) :
    splice F H a b s = F s := by
  rw [splice,if_neg (hab.trans_le hs).not_ge,release_right hab hs]

theorem splice_regular (h : Regular F) (hh : Allowed univ H)
    (ha : 0 < a) (hab : a < b) (he : H 1 = F a) : Regular (splice F H a b) := by
  constructor
  · rintro ⟨s,x⟩
    rcases lt_or_ge s a with hs|hs
    · have hl := hh.smooth.retime (φ:=fun r => Real.smoothTransition (2*r/a))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _))
      apply (hl (s,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(s,x))).eventually (gt_mem_nhds hs)]
        with z hz
      exact congrFun (if_pos (show z.1 ≤ a from hz.le)) _
    have hr := h.1.retime (release_smooth a b)
    apply (hr (s,x)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt (x:=(s,x))).eventually
      (lt_mem_nhds (by linarith : a/2 < s))] with z hz
    exact congrFun (splice_right ha hab he hz) _
  · intro s
    unfold splice
    split
    · exact (hh.good _).imm
    exact h.2 _

def counts (f g : Map) : Set ℕ :=
  {k | ∃ G : Movie, Regular G ∧ TransverseOn G 0 1 ∧ G 0 = f ∧ G 1 = g ∧
    (times G 0 1).ncard = k}

theorem splice_single (h : Regular F) (ha : 0 < a) (hat : a < t) (ht : t < 1)
    (ho : Ordinary F t y p A) (hfree : ∀ s ∈ Icc a 1, s ≠ t → Free (F s))
    (hj : Joined univ (F 0) (F a)) : 1 ∈ counts (F 0) (F 1) := by
  obtain ⟨H,hh,h0,h1⟩ := hj
  obtain ⟨b,hab,hbt⟩ := exists_between hat
  let G := splice F H a b
  have e : G =ᶠ[𝓝 t] F := by
    filter_upwards [lt_mem_nhds hbt] with s hs
    exact splice_event hab hs.le F H
  have ho' := ho.congr_germ e
  have he : times G 0 1 = {t} := by
    apply Set.ext
    intro s
    constructor
    · intro hs
      change s = t
      by_contra hn
      apply hs.2
      change Free (splice F H a b s)
      rw [splice]
      split
      · exact (hh.good _).free
      rename_i hs'
      have hx := release_between b (le_of_not_ge hs')
      refine hfree _ ⟨hx.1,hx.2.trans hs.1.2⟩ ?_
      rcases le_or_gt b s with hbs|hbs
      · rwa [release_right hab hbs]
      exact (hx.2.trans_lt (hbs.trans hbt)).ne
    · rintro (rfl : s = t)
      exact ⟨⟨(ha.trans hat).le,ht.le⟩,ho'.singular⟩
  refine ⟨G,splice_regular h hh ha hab h1,?_,?_,splice_event hab (hbt.trans ht).le F H,?_⟩
  · intro s hs
    rw [he,mem_singleton_iff] at hs
    exact hs.symm ▸ ⟨y,p,A,ho'⟩
  · simp [G,splice,ha.le,h0]
  rw [he,ncard_singleton]

end SphereQ
end
#print axioms SphereQ.splice_single
