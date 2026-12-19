import PlaceAngles
import Access

/-! # Transporting a center in the complement of the background -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments

def spliceCenter (c d : ℝ → Y) (t : ℝ) :=
  if t ≤ 1/2 then c (Real.smoothTransition (3*t)) else d (Real.smoothTransition (3*t-2))

variable {u : U} {a b c d : Y} {v w : ℝ → Y} {t : ℝ} {f g h : Map}

theorem splice_left (he : v 1 = w 0) (ht : t < 2/3) :
    spliceCenter v w t = v (Real.smoothTransition (3*t)) := by
  unfold spliceCenter
  split
  · rfl
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3*t-2 ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*t),he]

theorem splice_smooth (he : v 1 = w 0) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (spliceCenter v w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  rcases lt_or_ge s (2/3) with hs|hs
  · have h : ContDiff ℝ ∞ (fun t : ℝ => v (Real.smoothTransition (3*t))) :=
      hv.comp (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
    exact h.contDiffAt.congr_of_eventuallyEq
      ((gt_mem_nhds hs : ∀ᶠ t in 𝓝 s, t < 2/3).mono fun _ => splice_left he)
  have h : ContDiff ℝ ∞ (fun t : ℝ => w (Real.smoothTransition (3*t-2))) :=
    hw.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : 1/2 < s)] with t ht
  exact if_neg ht.not_ge

/-- During concatenation the path is allowed to go through the removed
point. It is pushed off that point after the background has been fixed. -/
def Trace (u : U) (f : Map) (a : Y) (g : Map) (b : Y) : Prop :=
  ∃ F : Movie, ∃ c : ℝ → Y, Allowed u F ∧ ContDiff ℝ ∞ c ∧
    F 0 = f ∧ c 0 = a ∧ F 1 = g ∧ c 1 = b ∧ ∀ t x, F t x ≠ c t

theorem Trace.trans (h1 : Trace u f a g b) (h2 : Trace u g b h c) : Trace u f a h c := by
  obtain ⟨F,v,hF,hv,h0,v0,h1',v1,hf⟩ := h1
  obtain ⟨G,w,hG,hw,k0,w0,k1,w1,hg⟩ := h2
  refine ⟨joinMovie F G,spliceCenter v w,hF.join hG (h1'.trans k0.symm),
    splice_smooth (v1.trans w0.symm) hv hw,?_,?_,?_,?_,?_⟩
  · simpa [joinMovie] using h0
  · simpa [spliceCenter] using v0
  · norm_num [joinMovie];exact k1
  · norm_num [spliceCenter];exact w1
  intro t x
  unfold joinMovie spliceCenter
  split
  · exact hf _ _
  exact hg _ _

theorem Trace.symm (h : Trace u f a g b) : Trace u g b f a := by
  obtain ⟨F,v,hF,hv,h0,v0,h1,v1,hf⟩ := h
  have hs : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
  exact ⟨fun t => F (1-t),fun t => v (1-t),⟨hF.smooth.retime hs,fun _ => hF.good _⟩,
    hv.comp hs,by simpa using h1,by simpa using v1,by simpa using h0,by simpa using v0,
    fun _ => hf _⟩

theorem Trace.refl (hf : Good u f) (ha : a ∉ range f) : Trace u f a f a :=
  ⟨_,fun _ => a,Tubes.static_allowed hf,contDiff_const,rfl,rfl,rfl,rfl,fun _ x e => ha ⟨x,e⟩⟩

theorem trace_near (hf : Good u f) (ha : a ∉ range f) :
    ∀ᶠ b in 𝓝 a, Trace u f a f b := by
  have ho := (isCompact_range hf.imm.1.continuous).isClosed.isOpen_compl
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  filter_upwards [ball_mem_nhds a hr] with b h
  refine ⟨_,Access.base a b,Tubes.static_allowed hf,Access.base_smooth a b,rfl,
    by simp [Access.base],rfl,by simp [Access.base],?_⟩
  intro t x hx
  have he := (convex_ball a r).segment_subset (mem_ball_self hr) h
  have hm : Access.base a b t ∈ ball a r := by
    apply he
    rw [segment_eq_image']
    exact ⟨_,Tubes.clock_mem t,rfl⟩
  exact hb hm ⟨x,hx⟩

theorem trace_static (hf : Good u f) (h : JoinedIn (range f)ᶜ a b) : Trace u f a f b := by
  obtain ⟨p,hp⟩ := h
  let B := {t | Trace u f a f (p t)}
  have hn (t) : ∀ᶠ s in 𝓝 t, Trace u f (p t) f (p s) :=
    (p.continuous.continuousAt (x:=t)).eventually (trace_near hf (hp t))
  have hcl : IsClopen B := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hn t] with s hs
      exact fun he => ht (Trace.trans he hs.symm)
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hn t] with s hs
    exact Trace.trans ht hs
  have init : 0 ∈ B := by
    change Trace u f a f (p 0)
    rw [p.source]
    exact Trace.refl hf (by simpa using hp 0)
  have h1 : Trace u f a f (p 1) :=
    (show 1 ∈ B by rw [hcl.eq_univ ⟨0,init⟩];exact mem_univ _)
  rwa [p.target] at h1

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.trace_static
