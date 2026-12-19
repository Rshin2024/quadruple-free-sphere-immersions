import EversionLowerData
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Conservation of jumps along a real parameter

A compactly supported integer-valued function with one-sided constant
germs and finitely many nonzero jumps has total jump zero. Values
assigned at the jump points themselves are immaterial.
-/

noncomputable section
open Set Filter Function
open scoped Topology
namespace SphereQ.Boundary

/-- Punctured local constancy determines a single common value, even
if isolated values of the function are changed. -/
theorem punctured_constant {u v : ℝ → ℤ}
    (h : ∀ t, ∀ᶠ s in 𝓝[≠] t, u s = v t) (a b : ℝ) : v a = v b := by
  have near : ∀ t ∈ (univ : Set ℝ), ∀ᶠ s in 𝓝[univ] t, v t = v s := by
    intro t _
    rw [nhdsWithin_univ]
    have hh : ∀ᶠ s in 𝓝 t, s ≠ t → u s = v t := eventually_nhdsWithin_iff.mp (h t)
    filter_upwards [eventually_eventually_nhds.mpr hh] with s hs
    by_cases he : s = t
    · rw [he]
    have hs' : ∀ᶠ r in 𝓝[≠] s, u r = v t :=
      ((hs.and (eventually_ne_nhds he)).mono fun _ hr => hr.1 hr.2).filter_mono nhdsWithin_le_nhds
    obtain ⟨r,hr,hr'⟩ := (hs'.and (h s)).exists
    exact hr.symm.trans hr'
  exact isPreconnected_univ.induction₂ (fun s t => v s = v t) near
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ a) (mem_univ b)

private def partialSum (B : Finset ℝ) (d : ℝ → ℤ) (t : ℝ) :=
  ∑ r ∈ B, if r < t then d r else 0

private theorem sum_left (B : Finset ℝ) (d : ℝ → ℤ) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, partialSum B d s = partialSum B d t := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ r ∈ B, r < s ↔ r < t := by
    apply (eventually_all_finset B).mpr
    intro r _
    by_cases hr : r < t
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr)] with s hs
      exact iff_of_true hs hr
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (fun h => hr (h.trans hs)) hr
  filter_upwards [h] with s hs
  exact Finset.sum_congr rfl fun r hr => by simp only [hs r hr]

private theorem sum_right (B : Finset ℝ) (d : ℝ → ℤ) (hd : support d ⊆ B) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, partialSum B d s = partialSum B d t + d t := by
  have h : ∀ᶠ s in 𝓝[>] t, ∀ r ∈ B, r < s ↔ r ≤ t := by
    apply (eventually_all_finset B).mpr
    intro r _
    rcases le_or_gt r t with hr|hr
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (hr.trans_lt hs) hr
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with s hs
    exact iff_of_false (not_lt.mpr hs.le) (not_le.mpr hr)
  have hsingle : (∑ r ∈ B, if r = t then d r else 0) = d t := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i hn
      exact (by_contra fun ne => hn (hd (Ne.symm ne)))
  filter_upwards [h] with s hs
  unfold partialSum
  rw [← hsingle,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [hs r hr]
  rcases lt_trichotomy r t with hl|hl|hl
  · simp [hl,hl.le,hl.ne]
  · simp [hl]
  · simp [hl.not_ge,hl.not_gt,hl.ne']

theorem line_total {u l r : ℝ → ℤ}
    (hl : ∀ t, ∀ᶠ s in 𝓝[<] t, u s = l t)
    (hr : ∀ t, ∀ᶠ s in 𝓝[>] t, u s = r t)
    (hfin : HasFiniteSupport (fun t => r t - l t))
    {a b : ℝ} (hs : ∀ t ∉ Icc a b, l t = 0 ∧ r t = 0) :
    ∑ᶠ t, (r t - l t) = 0 := by
  let d := fun t => r t - l t
  let B := hfin.toFinset
  have hm : support d ⊆ B := fun _ hx => hfin.mem_toFinset.mpr hx
  have hb (s : ℝ) (hs' : s ∈ B) : s ∈ Icc a b := by
    have hn : r s - l s ≠ 0 := hfin.mem_toFinset.mp hs'
    by_contra he
    exact hn (by rw [(hs s he).1,(hs s he).2,sub_zero])
  have h : ∀ t, ∀ᶠ s in 𝓝[≠] t,
      u s - partialSum B d s = l t - partialSum B d t := by
    intro t
    rw [← nhdsLT_sup_nhdsGT,eventually_sup]
    constructor
    · filter_upwards [hl t,sum_left B d t] with s hu hp
      rw [hu,hp]
    · filter_upwards [hr t,sum_right B d hm t] with s hu hp
      rw [hu,hp]
      unfold d
      omega
  have he := punctured_constant (u := fun s => u s - partialSum B d s)
    (v := fun t => l t - partialSum B d t) h (a-1) (b+1)
  have ha : partialSum B d (a-1) = 0 := by
    apply Finset.sum_eq_zero
    intro s h'
    rw [if_neg (by linarith [(hb s h').1] : ¬ s < a-1)]
  have hb' : partialSum B d (b+1) = ∑ᶠ t, d t := by
    rw [finsum_eq_sum d hfin]
    exact Finset.sum_congr rfl fun s h' => if_pos (by linarith [(hb s h').2])
  rw [ha,hb',(hs _ (fun h' => by linarith [h'.1] : a-1 ∉ Icc a b)).1,
    (hs _ (fun h' => by linarith [h'.2] : b+1 ∉ Icc a b)).1] at he
  change ∑ᶠ t, d t = 0
  omega

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.line_total
