import EversionLowerRestrict

/-!
# Conservation along a compact part of a regular level set

Subtract the restriction to one compact oriented arc at a time. The
one-sided values at its endpoints are retained in the accounting, so
the remaining data are supported away from the relative interior of
that arc. A finite cover finishes the argument.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {e : (Z × ℝ) ≃L[ℝ] E} {f : E → Z} {u l r : E → ℤ}

namespace Arc
variable (B : Arc e f)

def read (v : E → ℤ) : ℝ → ℤ := (Icc B.a B.b).indicator (v ∘ B.p)

theorem left_end (l : E → ℤ) : B.left l (B.p B.a) = 0 := by
  apply indicator_of_notMem
  rw [B.interval Ioc_subset_Icc_self (left_mem_Icc.mpr B.lt.le)]
  simp

theorem right_end (r : E → ℤ) : B.right r (B.p B.b) = 0 := by
  apply indicator_of_notMem
  rw [B.interval Ico_subset_Icc_self (right_mem_Icc.mpr B.lt.le)]
  simp

theorem line_left (h : Signal e f u l r) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, B.read (B.piece u) s = B.read (B.left l) t := by
  by_cases ht : t ∈ Icc B.a B.b
  · rw [read,read,indicator_of_mem ht,comp_apply]
    rcases ht.1.eq_or_lt with he|he
    · subst t
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (show s ∉ Icc B.a B.b from fun h' =>
        (show s < B.a from hs).not_ge h'.1),B.left_end]
    · filter_upwards [Icc_mem_nhdsLT_of_mem (show t ∈ Ioc B.a B.b from ⟨he,ht.2⟩),
        (B.restrict h B.p t (B.motion t ht)).1] with s hs hh
      rw [indicator_of_mem hs,comp_apply,hh]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isClosed_Icc.isOpen_compl.eventually_mem ht)] with s hs
    rw [read,read,indicator_of_notMem ht,indicator_of_notMem hs]

theorem line_right (h : Signal e f u l r) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, B.read (B.piece u) s = B.read (B.right r) t := by
  by_cases ht : t ∈ Icc B.a B.b
  · rw [read,read,indicator_of_mem ht,comp_apply]
    rcases ht.2.eq_or_lt with he|he
    · subst t
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (show s ∉ Icc B.a B.b from fun h' =>
        (show B.b < s from hs).not_ge h'.2),B.right_end]
    · filter_upwards [Icc_mem_nhdsGT_of_mem (show t ∈ Ico B.a B.b from ⟨ht.1,he⟩),
        (B.restrict h B.p t (B.motion t ht)).2] with s hs hh
      rw [indicator_of_mem hs,comp_apply,hh]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isClosed_Icc.isOpen_compl.eventually_mem ht)] with s hs
    rw [read,read,indicator_of_notMem ht,indicator_of_notMem hs]

theorem line_cut (h : Signal e f u l r) (hd : HasFiniteSupport (r-l)) :
    ∑ᶠ x, (B.right r x - B.left l x) = 0 := by
  let d := fun t => B.read (B.right r) t - B.read (B.left l) t
  have he (t) (ht : t ∉ Icc B.a B.b) :
      B.read (B.left l) t = 0 ∧ B.read (B.right r) t = 0 :=
    ⟨indicator_of_notMem ht _,indicator_of_notMem ht _⟩
  have hm (t) (ht : t ∈ Icc B.a B.b) :
      d t = (B.right r - B.left l) (B.p t) := by
    simp only [d,read,indicator_of_mem ht,comp_apply,Pi.sub_apply]
  have hw {t} (ht : t ∈ support d) : t ∈ Icc B.a B.b := by
    by_contra hn
    exact ht (by unfold d; rw [(he _ hn).1,(he _ hn).2,sub_zero])
  have hi : InjOn B.p (support d) := by
    intro s hs t ht heq
    exact (B.clock _ (hw hs)).symm.trans ((congrArg B.l heq).trans (B.clock _ (hw ht)))
  have hs : support (B.right r - B.left l) ⊆ B.p '' support d := by
    intro x hx
    have hcl : x ∈ B.closed := by
      by_contra hn
      have ho := B.outside hn u l r
      exact hx (by rw [Pi.sub_apply,ho.2.1,ho.2.2,sub_zero])
    obtain ⟨t,ht,rfl⟩ := hcl
    exact ⟨t,(hm t ht).trans_ne hx,rfl⟩
  obtain ⟨hfin,heq⟩ := transport_sum (B.jump_finite hd) hi hs (fun t ht => hm t (hw ht))
  exact heq.symm.trans (line_total (B.line_left h) (B.line_right h) hfin he)

end Arc


/-- Finite arc excision. The interior compact subsets used in the
induction need not themselves be submanifolds. -/
theorem balance_cover {K : Set E} (hc : IsCompact K) (hz : ∀ x ∈ K, f x = 0)
    (h : Signal e f u l r) (hd : HasFiniteSupport (r-l))
    (hout : ∀ x ∉ K, u x = 0 ∧ l x = 0 ∧ r x = 0)
    (s : Finset (Arc e f)) (hs : ∀ x ∈ K, ∃ B ∈ s, x ∈ B.middle) :
    ∑ᶠ x, (r x - l x) = 0 := by
  classical
  induction s using Finset.induction_on generalizing K u l r with
  | empty =>
    have he (x : E) : r x - l x = 0 := by
      have hn : x ∉ K := fun hx => by simpa using hs x hx
      rw [(hout x hn).2.1,(hout x hn).2.2,sub_zero]
    simp [he]
  | @insert B s _ ih =>
    let K' := K \ B.middle
    let u' := u - B.piece u
    let l' := l - B.left l
    let r' := r - B.right r
    have heq : r' - l' = (r-l) - (B.right r - B.left l) := by
      ext x
      simp only [r',l',Pi.sub_apply]
      omega
    have hd' : HasFiniteSupport (r'-l') := by
      rw [heq]
      exact hd.sub (B.jump_finite hd)
    have hsub : ∀ x ∈ K', ∃ C ∈ s, x ∈ C.middle := by
      intro x hx
      obtain ⟨C,hC,hm⟩ := hs x hx.1
      rcases Finset.mem_insert.mp hC with rfl|hC'
      · exact (hx.2 hm).elim
      exact ⟨_,hC',hm⟩
    have hout' : ∀ x ∉ K', u' x = 0 ∧ l' x = 0 ∧ r' x = 0 := by
      intro x hx
      by_cases hm : x ∈ B.middle
      · obtain ⟨hu,hl,hr⟩ := B.inside hm u l r
        simp [u',l',r',hu,hl,hr]
      obtain ⟨hu,hl,hr⟩ := hout x (fun hk => hx ⟨hk,hm⟩)
      simp only [u',l',r',Pi.sub_apply,Arc.piece,Arc.left,Arc.right,indicator_apply,hu,hl,hr]
      simp
    have ht := ih (B.remove hc hz) (fun x hx => hz x hx.1) (h.sub (B.restrict h))
      hd' hout' hsub
    change ∑ᶠ x, (r'-l') x = 0 at ht
    rw [heq] at ht
    change ∑ᶠ x, ((r-l) x - (B.right r-B.left l) x) = 0 at ht
    rw [finsum_sub_distrib hd (B.jump_finite hd)] at ht
    exact (sub_eq_zero.mp ht).trans (B.line_cut h hd)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem signal_balance {K : Set E} (hc : IsCompact K) (hz : ∀ x ∈ K, f x = 0)
    (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hs : ∀ x ∈ K, Surjective (fderiv ℝ f x))
    (h : Signal e f u l r) (hd : HasFiniteSupport (r-l))
    (hout : ∀ x ∉ K, u x = 0 ∧ l x = 0 ∧ r x = 0) :
    ∑ᶠ x, (r x - l x) = 0 := by
  classical
  choose B hB using fun x hx => arc_through e (hf x hx) (hz x hx) (hs x hx)
  let V := fun x hx => {y | f y = 0 → y ∈ (B x hx).middle}
  have hm (x) (hx : x ∈ K) : V x hx ∈ 𝓝 x := (B x hx).open_at (hB _ _)
  obtain ⟨s,hcov⟩ := hc.elim_nhds_subcover' V hm
  apply balance_cover hc hz h hd hout (s.image (fun x : K => B x.val x.property))
  intro x hx
  obtain ⟨w,hw,hV⟩ := mem_iUnion₂.mp (hcov hx)
  exact ⟨B w.val w.property,Finset.mem_image.mpr ⟨w,hw,rfl⟩,hV (hz x hx)⟩

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.signal_balance
