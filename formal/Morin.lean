import MorinLocal

/-!
# Retaining one central crossing between two arbitrary free paths

Both splices preserve the central germ. For a hypothetical free eversion
this makes a based loop with one transverse event, based at the outward
inclusion. No homotopy classification of loops is used in this step.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


open ChartMovie.Crossing (World Levels)

variable {r : ℝ} {G H : Movie} {A : World →L[ℝ] Levels}

theorem place_middle (hc : Cancellation) :
    ∃ G : Movie, ∃ r ∈ Ioo (0:ℝ) (1/4), ∃ A, Regular G ∧ Ordinary G 0 common four A ∧
      (∀ s ∈ Icc (-r) r, s ≠ 0 → Free (G s)) ∧
      Joined univ outward (G (-r)) ∧ Joined univ (G r) inward := by
  obtain ⟨G,r,hr,hg,ho,hf,h₁,h₂⟩ := interval
  have h := hr.1
  have hm : -r ≤ r := by linarith
  obtain ⟨x,hx⟩ := At.exists (f:=G (-r)) (u:=univ)
    ⟨hg.2 _,hf _ (left_mem_Icc.mpr hm) (by linarith),fun _ => mem_univ _⟩
  obtain ⟨y,hy⟩ := At.exists (f:=G r) (u:=univ)
    ⟨hg.2 _,hf _ (right_mem_Icc.mpr hm) h.ne',fun _ => mem_univ _⟩
  have hs := reciprocal hc h hg ho hf hx hy
  have he : At univ outward (cls e) := ⟨e.property,rfl⟩
  rcases hc.distance x (cls e) with h0|h0
  · have hj := (at_iff he hx).mpr h0.symm
    exact ⟨G,r,hr,_,hg,ho,hf,hj,by rw [h₁]; exact (joined_mirror hj).symm.trans round_mirror⟩
  have hj := (at_iff he hy).mpr (hc h0 hs)
  refine ⟨reverseAt G 0,r,hr,_,hg.reverseAt 0,ho.reverse hg,?_,?_,?_⟩
  · intro s h₀ hn
    rw [reverseAt]
    exact hf _ ⟨by linarith [h₀.2],by linarith [h₀.1]⟩ (sub_ne_zero.mpr hn.symm)
  · simpa [reverseAt] using hj
  · rw [reverseAt,zero_sub,h₂]
    exact (joined_mirror hj).symm.trans round_mirror

def offset (G : Movie) : Movie := fun t => G (t-1/2)

theorem shifted (ho : Ordinary G 0 common four A) :
    Ordinary (offset G) (1/2) common four A := by
  have he : offset G (1/2) = G 0 := by rw [offset,sub_self]
  refine ⟨ho.distinct,by rw [he];exact ho.value,by rw [he];exact ho.full,
    by rw [he];exact ho.other,?_,ho.independent,ho.triples⟩
  intro i v
  have h : based (offset G) (1/2) common = based G 0 common := by
    funext t x
    simp [based,offset]
  rw [h]
  exact ho.normal i v

def half (G H : Movie) (r : ℝ) := splice (offset G) H (1/2-r) (1/2-r/2)

theorem half_regular (hr : r ∈ Ioo (0:ℝ) (1/4)) (hg : Regular G)
    (hH : Allowed univ H) (he : H 1 = G (-r)) : Regular (half G H r) :=
  splice_regular (hg.retime (φ:=fun t => t-1/2) (contDiff_id.sub contDiff_const))
    hH (by linarith [hr.2]) (by linarith [hr.1]) (by rw [offset,show 1/2-r-1/2 = -r by ring];exact he)

theorem half_late (hr : 0 < r) (G H : Movie) {s : ℝ} (hs : 1/2-r/2 ≤ s) :
    half G H r s = G (s-1/2) :=
  splice_event (a:=1/2-r) (by linarith) hs _ _

theorem half_start (hr : r ∈ Ioo (0:ℝ) (1/4)) (G H : Movie) :
    half G H r 0 = H 0 := by
  rw [half,splice,if_pos (show (0:ℝ) ≤ 1/2-r by linarith [hr.2])]
  simp

theorem half_free (hr : 0 < r) (hH : Allowed univ H)
    (hf : ∀ s ∈ Icc (-r) r, s ≠ 0 → Free (G s)) {s : ℝ} (hs : s < 1/2) :
    Free (half G H r s) := by
  rw [half,splice]
  split
  · exact (hH.good _).free
  rename_i h
  have hh := release_between (1/2-r/2) (show 1/2-r ≤ s by linarith)
  exact hf _ ⟨by linarith [hh.1],by linarith [hh.2]⟩ (by linarith [hh.2])

def bridge (G H J : Movie) (r s : ℝ) : Map :=
  if s ≤ 1/2 then half G H r s else half (reverseAt G 0) J r (1-s)

theorem bridge_germ (hr : 0 < r) (G H J : Movie) : bridge G H J r =ᶠ[𝓝 (1/2)] offset G := by
  filter_upwards [Ioo_mem_nhds
    (show 1/2-r/2 < 1/2 by linarith) (show 1/2 < 1/2+r/2 by linarith)] with s hs
  rw [bridge]
  split
  · exact half_late hr G H hs.1.le
  rw [half_late hr _ _ (by linarith [hs.2]),reverseAt,offset,show 0-(1-s-1/2)=s-1/2 by ring]

theorem bridge_regular {J : Movie} (hr : r ∈ Ioo (0:ℝ) (1/4)) (hg : Regular G)
    (hH : Allowed univ H) (hJ : Allowed univ J)
    (he : H 1 = G (-r)) (he' : J 1 = G r) : Regular (bridge G H J r) := by
  have hleft := half_regular hr hg hH he
  have hright := half_regular hr (hg.reverseAt 0) hJ (by simpa [reverseAt] using he')
  have hs := hright.retime (φ:=fun s => 1-s) (contDiff_const.sub contDiff_id)
  constructor
  · rintro ⟨t,x⟩
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · apply (hleft.1 (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually (gt_mem_nhds ht)]
        with z hz
      exact congrFun (if_pos (show z.1 ≤ 1/2 from hz.le)) _
    · have ho := hg.retime (φ:=fun s => s-1/2) (contDiff_id.sub contDiff_const)
      apply (ho.1 (1/2,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(1/2,x))).eventually
        (bridge_germ hr.1 G H J)] with z hz
      exact congrFun hz _
    · apply (hs.1 (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually (lt_mem_nhds ht)]
        with z hz
      exact congrFun (if_neg (show ¬ z.1 ≤ 1/2 from hz.not_ge)) _
  intro t
  rw [bridge]
  split
  · exact hleft.2 t
  exact hright.2 _

theorem one_crossing {f g : Map} (hr : r ∈ Ioo (0:ℝ) (1/4)) (hg : Regular G)
    (ho : Ordinary G 0 common four A) (hf : ∀ s ∈ Icc (-r) r, s ≠ 0 → Free (G s))
    (h₀ : Joined univ f (G (-r))) (h₁ : Joined univ (G r) g) : 1 ∈ counts f g := by
  obtain ⟨H,hH,hH₀,hH₁⟩ := h₀
  obtain ⟨J,hJ,hJ₀,hJ₁⟩ := h₁.symm
  have h := hr.1
  have he := (shifted ho).congr_germ (bridge_germ h G H J)
  have ht : times (bridge G H J r) 0 1 = {1/2} := by
    ext t
    constructor
    · intro hh
      change t = _
      by_contra hn
      apply hh.2
      rw [bridge]
      split
      · rename_i hl
        exact half_free h hH hf (lt_of_le_of_ne hl hn)
      rename_i hl
      apply half_free h hJ _ (by linarith : 1-t < 1/2)
      intro s hs hs'
      exact hf (0-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩ (sub_ne_zero.mpr hs'.symm)
    · rintro (rfl : t = 1/2)
      exact ⟨⟨by norm_num,by norm_num⟩,he.singular⟩
  refine ⟨_,bridge_regular hr hg hH hJ hH₁ hJ₁,?_,?_,?_,?_⟩
  · intro s hs
    rw [ht,mem_singleton_iff] at hs
    exact hs.symm ▸ ⟨_,_,_,he⟩
  · simp [bridge,half_start hr,hH₀]
  · norm_num [bridge,half_start hr,hJ₀]
  · rw [ht,ncard_singleton]

theorem eversion (hc : Cancellation) : 1 ∈ counts outward inward := by
  obtain ⟨G,r,hr,A,hg,ho,hf,h₀,h₁⟩ := place_middle hc
  exact one_crossing hr hg ho hf h₀ h₁

theorem based_loop (hc : Cancellation) (h : Joined univ outward inward) :
    1 ∈ counts outward outward := by
  obtain ⟨G,r,hr,A,hg,ho,hf,h₀,h₁⟩ := place_middle hc
  exact one_crossing hr hg ho hf h₀ (h₁.trans h.symm)

theorem reduce_separation (hc : Cancellation) (h : 1 ∉ counts outward outward) : Separation :=
  fun he => h (based_loop hc he)

end SphereQ.Morin
end
#print axioms SphereQ.Morin.eversion
#print axioms SphereQ.Morin.reduce_separation
