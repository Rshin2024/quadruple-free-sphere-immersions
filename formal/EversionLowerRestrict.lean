import EversionLowerJumps
import EversionLowerArc

/-!
# Restriction to an oriented arc

We record the left and right values of a function along every positive
local parameter. At the lower cut only the right value survives. At
the upper cut only the left value survives. This rule is independent
of the choice of arc parameter.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace SphereQ.Boundary

theorem transport_sum {α β : Type} {p : α → β} {d : α → ℤ} {w : β → ℤ}
    (hw : HasFiniteSupport w) (hi : InjOn p (support d)) (hs : support w ⊆ p '' support d)
    (he : ∀ x ∈ support d, d x = w (p x)) :
    HasFiniteSupport d ∧ ∑ᶠ x, d x = ∑ᶠ y, w y := by
  classical
  have hm : MapsTo p (support d) (support w) :=
    fun x hx => (he x hx).symm.trans_ne hx
  have hd : HasFiniteSupport d :=
    (Set.Finite.subset hw (image_subset_iff.mpr hm)).of_finite_image hi
  refine ⟨hd,?_⟩
  rw [finsum_eq_sum d hd,finsum_eq_sum w hw]
  apply Finset.sum_bij (fun x _ => p x)
  · exact fun _ hx => hw.mem_toFinset.mpr (hm (hd.mem_toFinset.mp hx))
  · exact fun _ hx _ hy => hi (hd.mem_toFinset.mp hx) (hd.mem_toFinset.mp hy)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hs (hw.mem_toFinset.mp hy)
    exact ⟨x,hd.mem_toFinset.mpr hx,rfl⟩
  · exact fun x hx => he x (hd.mem_toFinset.mp hx)

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {e : (Z × ℝ) ≃L[ℝ] E} {f : E → Z} {u l r : E → ℤ}

def Signal (e : (Z × ℝ) ≃L[ℝ] E) (f : E → Z) (u l r : E → ℤ) : Prop :=
  ∀ (p : ℝ → E) (t : ℝ), Curve e f p t →
    (∀ᶠ s in 𝓝[<] t, u (p s) = l (p t)) ∧ (∀ᶠ s in 𝓝[>] t, u (p s) = r (p t))

theorem Signal.sub {u' l' r' : E → ℤ} (h : Signal e f u l r) (h' : Signal e f u' l' r') :
    Signal e f (u-u') (l-l') (r-r') := by
  intro p t hp
  constructor
  · filter_upwards [(h p t hp).1,(h' p t hp).1] with s hs hs'
    exact congrArg₂ (· - ·) hs hs'
  · filter_upwards [(h p t hp).2,(h' p t hp).2] with s hs hs'
    exact congrArg₂ (· - ·) hs hs'

namespace Arc
variable (B : Arc e f) {p : ℝ → E} {t : ℝ}

/-- Pointwise data and its left and right restrictions. -/
def piece (u : E → ℤ) := B.closed.indicator u
def left (l : E → ℤ) := (B.p '' Ioc B.a B.b).indicator l
def right (r : E → ℤ) := (B.p '' Ico B.a B.b).indicator r

theorem middle_left : B.middle ⊆ B.p '' Ioc B.a B.b := image_mono Ioo_subset_Ioc_self
theorem middle_right : B.middle ⊆ B.p '' Ico B.a B.b := image_mono Ioo_subset_Ico_self
theorem middle_closed : B.middle ⊆ B.closed := image_mono Ioo_subset_Icc_self
theorem left_closed : B.p '' Ioc B.a B.b ⊆ B.closed := image_mono Ioc_subset_Icc_self
theorem right_closed : B.p '' Ico B.a B.b ⊆ B.closed := image_mono Ico_subset_Icc_self

theorem left_rule (hp : Curve e f p t) :
    ∀ᶠ s in 𝓝[<] t, p s ∈ B.closed ↔ p t ∈ B.p '' Ioc B.a B.b := by
  by_cases hx : p t ∈ B.closed
  · obtain ⟨z,hz,he⟩ := hx
    have hpos : 0 < weight e f B.l (p t) := he ▸ B.pos z hz
    have ht : B.l (p t) = z := he ▸ B.clock z hz
    have hu : ∀ᶠ s in 𝓝 t, p s ∈ B.closed ↔ B.l (p s) ∈ Icc B.a B.b := by
      have hi := B.onto z hz
      rw [he] at hi
      filter_upwards [hp.level,hp.continuousAt.tendsto.eventually hi] with s hs hg
      constructor
      · rintro ⟨y,hy,hye⟩
        rwa [← hye,B.clock y hy]
      · exact fun h => ⟨_,h,hg hs⟩
    have hlow : ∀ᶠ s in 𝓝[<] t, B.a ≤ B.l (p s) ↔ B.a < z := by
      rcases hz.1.eq_or_lt with h|h
      · filter_upwards [(hp.increases B.l.differentiableAt hpos).1] with s hs
        exact iff_of_false (not_le_of_gt (hs.trans_eq (ht.trans h.symm))) (by rw [h]; exact lt_irrefl _)
      · have hh := (B.l.continuous.continuousAt.comp hp.continuousAt).tendsto.eventually
          (lt_mem_nhds (h.trans_eq ht.symm))
        exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hs => iff_of_true hs.le h
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hlow,
      (hp.increases B.l.differentiableAt hpos).1] with s hs h₁ h₂
    rw [hs,mem_Icc,h₁,← he,B.interval Ioc_subset_Icc_self hz,mem_Ioc]
    exact and_congr_right fun _ => iff_of_true (h₂.le.trans (ht.le.trans hz.2)) hz.2
  · have hh := hp.continuousAt.eventually_mem (B.compact.isClosed.isOpen_compl.mem_nhds hx)
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hs =>
      iff_of_false hs (fun h => hx (B.left_closed h))


theorem right_rule (hp : Curve e f p t) :
    ∀ᶠ s in 𝓝[>] t, p s ∈ B.closed ↔ p t ∈ B.p '' Ico B.a B.b := by
  by_cases hx : p t ∈ B.closed
  · obtain ⟨z,hz,he⟩ := hx
    have hpos : 0 < weight e f B.l (p t) := he ▸ B.pos z hz
    have ht : B.l (p t) = z := he ▸ B.clock z hz
    have hu : ∀ᶠ s in 𝓝 t, p s ∈ B.closed ↔ B.l (p s) ∈ Icc B.a B.b := by
      have hi := B.onto z hz
      rw [he] at hi
      filter_upwards [hp.level,hp.continuousAt.tendsto.eventually hi] with s hs hg
      constructor
      · rintro ⟨y,hy,hye⟩
        rwa [← hye,B.clock y hy]
      · exact fun h => ⟨_,h,hg hs⟩
    have hhigh : ∀ᶠ s in 𝓝[>] t, B.l (p s) ≤ B.b ↔ z < B.b := by
      rcases hz.2.eq_or_lt with h|h
      · filter_upwards [(hp.increases B.l.differentiableAt hpos).2] with s hs
        exact iff_of_false (not_le_of_gt ((ht.trans h).symm.trans_lt hs))
          (by rw [h]; exact lt_irrefl _)
      · have hh := (B.l.continuous.continuousAt.comp hp.continuousAt).tendsto.eventually
          (gt_mem_nhds (ht.trans_lt h))
        exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hs => iff_of_true hs.le h
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hhigh,
      (hp.increases B.l.differentiableAt hpos).2] with s hs h₁ h₂
    rw [hs,mem_Icc,h₁,← he,B.interval Ico_subset_Icc_self hz,mem_Ico]
    exact and_congr_left fun _ => iff_of_true (hz.1.trans (ht.ge.trans h₂.le)) hz.1
  · have hh := hp.continuousAt.eventually_mem (B.compact.isClosed.isOpen_compl.mem_nhds hx)
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hs =>
      iff_of_false hs (fun h => hx (B.right_closed h))

theorem restrict (h : Signal e f u l r) : Signal e f (B.piece u) (B.left l) (B.right r) := by
  classical
  intro p t hp
  constructor
  · filter_upwards [(h p t hp).1,B.left_rule hp] with s hs he
    simp only [piece,left,indicator_apply,he,hs]
  · filter_upwards [(h p t hp).2,B.right_rule hp] with s hs he
    simp only [piece,right,indicator_apply,he,hs]

theorem inside {x : E} (hx : x ∈ B.middle) (u l r : E → ℤ) :
    B.piece u x = u x ∧ B.left l x = l x ∧ B.right r x = r x :=
  ⟨indicator_of_mem (B.middle_closed hx) _,indicator_of_mem (B.middle_left hx) _,
    indicator_of_mem (B.middle_right hx) _⟩

theorem outside {x : E} (hx : x ∉ B.closed) (u l r : E → ℤ) :
    B.piece u x = 0 ∧ B.left l x = 0 ∧ B.right r x = 0 :=
  ⟨indicator_of_notMem hx _,indicator_of_notMem (fun h => hx (B.left_closed h)) _,
    indicator_of_notMem (fun h => hx (B.right_closed h)) _⟩

theorem jump_finite (hd : HasFiniteSupport (r-l)) :
    HasFiniteSupport (B.right r - B.left l) := by
  apply Set.Finite.subset ((hd.insert (B.p B.a)).insert (B.p B.b))
  intro x hx
  change B.right r x - B.left l x ≠ 0 at hx
  by_cases h : x ∈ B.closed
  · obtain ⟨t,ht,rfl⟩ := h
    rcases ht.1.eq_or_lt with he|he
    · exact .inr (.inl (congrArg B.p he.symm))
    rcases ht.2.eq_or_lt with he'|he'
    · exact .inl (congrArg B.p he')
    have hh := B.inside (show B.p t ∈ B.middle from ⟨t,⟨he,he'⟩,rfl⟩) 0 l r
    rw [hh.2.1,hh.2.2] at hx
    exact .inr (.inr hx)
  · have hh := B.outside h 0 l r
    exact False.elim (hx (by rw [hh.2.1,hh.2.2,sub_zero]))

end Arc
end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.Arc.restrict
