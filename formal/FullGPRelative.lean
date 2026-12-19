import FullGPMultiplier
import FullGPCount

/-!
# Simultaneous relative perturbation

First vary polynomial coefficients and then choose an arbitrarily
small time shear. The original tails and open target are preserved.
If the original fourfold events were already ordinary, the number of
events is unchanged. This includes preservation of quadruple avoidance.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation)

variable {F G : Movie} {u : U} {ε : ℝ}

theorem variation_small (hf : Regular F) (hu : IsOpen u) (hi : ∀ t x, F t x ∈ u)
    (hε : 0 < ε) :
    ∀ᶠ d : Coefficients in 𝓝 0, Regular (variation F d) ∧
      (∀ t x, variation F d t x ∈ u) ∧ ∀ t x, dist (variation F d t x) (F t x) < ε := by
  have hs : ∀ᶠ d : Coefficients in 𝓝 0, ∀ t ∈ I,
      Imm (variation F d t) ∧ ∀ x, variation F d t x ∈ u ∧
        dist (variation F d t x) (F t x) < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have h₀ : Imm (Trace.surfaces hf.1 (0,t)).map := by
      change Imm (variation F 0 t)
      rw [Trace.variation_zero]
      exact hf.2 t
    apply ((Trace.first hf.1).imm h₀).and
    apply uniform_eventual
    intro x
    have hc : Continuous (fun w : (Coefficients × ℝ) × S =>
        variation F w.1.1 w.1.2 w.2) := (Trace.first hf.1).value
    have hd := hc.dist (hf.1.cont.comp (continuous_fst.snd.prodMk continuous_snd))
    apply Eventually.and
    · apply (hc.continuousAt (x:=((0,t),x))).preimage_mem_nhds
      change u ∈ 𝓝 (variation F 0 t x)
      rw [Trace.variation_zero]
      exact hu.mem_nhds (hi _ _)
    · exact (hd.tendsto ((0,t),x)).eventually
        (gt_mem_nhds (by change dist (variation F 0 t x) (F t x) < ε
                         rwa [Trace.variation_zero,dist_self]))
  filter_upwards [hs] with d hd
  have h (t : ℝ) : Imm (variation F d t) ∧
      ∀ x, variation F d t x ∈ u ∧ dist (variation F d t x) (F t x) < ε := by
    by_cases ht : t ∈ OpenI
    · exact hd t (Ioo_subset_Icc_self ht)
    rw [Trace.variation_off _ _ ht]
    exact ⟨hf.2 _,fun x => ⟨hi t x,by rwa [dist_self]⟩⟩
  exact ⟨⟨Trace.variation_smooth hf.1 d,fun t => (h t).1⟩,
    fun t x => ((h t).2 x).1,fun t x => ((h t).2 x).2⟩

structure Relative (F G : Movie) (u : U) (ε : ℝ) : Prop where
  regular : Regular G
  inside : ∀ t x, G t x ∈ u
  tails : ∀ t ∉ OpenI, G t = F t
  small : ∀ t x, dist (G t x) (F t x) < ε
  ordinary : TransverseOn G 0 1
  lower : ∀ n, 2 ≤ n → n ≤ 4 → Interior G n
  no_five : NoFive G
  stable : TransverseOn F 0 1 → (times G 0 1).ncard = (times F 0 1).ncard

theorem relative (hf : Regular F) (hu : IsOpen u) (hi : ∀ t x, F t x ∈ u)
    (h0 : Free (F 0)) (h1 : Free (F 1)) (hε : 0 < ε) :
    ∃ G, Relative F G u ε := by
  have hc : ∀ᶠ d : Coefficients in 𝓝 0, TransverseOn F 0 1 →
      (events (variation F d)).ncard = (times F 0 1).ncard := by
    by_cases ht : TransverseOn F 0 1
    · exact (event_count hf ht h0 h1).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ht h).elim
  obtain ⟨d,⟨h₂,h₃,h₄,h₅⟩,⟨hr,hu',hv⟩,hd⟩ :=
    Boundary.exists_near (simultaneous hf.1)
      ((variation_small hf hu hi (half_pos hε)).and hc)
  let H := variation F d
  have he : ∀ t ∉ OpenI, H t = F t := fun t => Trace.variation_off _ _
  have hs : Stage H := ⟨hr,by rw [he _ (by simp [OpenI])]; exact h0,
    by rw [he _ (by simp [OpenI])]; exact h1,h₄,h₅⟩
  obtain ⟨b,hb,hp⟩ := hs.prepare (small_tilt hr.1 (half_pos hε))
  have ht := hp.transverse hs
  refine ⟨tilted H b,hp.safe.regular hr,fun t x => hu' (oldTime H b x t) x,
    fun t h => (hp.safe.tilted_off h).trans (he t h),?_,ht,?_,no_five_of_ordinary ht,
    fun h => (shear_count hr hp).trans (hd h)⟩
  · intro t x
    have h := add_lt_add (hb t x) (hv t x)
    rw [add_halves] at h
    exact (dist_triangle _ (H t x) _).trans_lt h
  · intro n hl hu
    interval_cases n
    · exact tilt_interior hr hp.safe h₂ (by decide)
    · exact tilt_interior hr hp.safe h₃ (by decide)
    · exact tilt_interior hr hp.safe h₄ (by decide)

namespace Relative

theorem start (h : Relative F G u ε) : G 0 = F 0 := h.tails _ (by simp [OpenI])

theorem finish (h : Relative F G u ε) : G 1 = F 1 := h.tails _ (by simp [OpenI])

theorem generic (h : Relative F G u ε) (h0 : Free (F 0)) (h1 : Free (F 1))
    (ha : Access.Generic (F 0)) (hb : Access.Generic (F 1)) :
    Generic G :=
  FullGP.generic h.regular (by rwa [h.start]) (by rwa [h.finish])
    (by rwa [h.start]) (by rwa [h.finish]) h.ordinary
    (h.lower 2 le_rfl (by decide)) (h.lower 3 (by decide) (by decide))

theorem preserves_free (h : Relative F G u ε) (hf : ∀ t ∈ I, Free (F t)) :
    ∀ t ∈ I, Free (G t) := by
  have he : times F 0 1 = ∅ := eq_empty_of_forall_notMem fun _ hs => hs.2 (hf _ hs.1)
  have ht : TransverseOn F 0 1 := fun t hs => (hs.2 (hf t hs.1)).elim
  have hc := h.stable ht
  rw [he,ncard_empty] at hc
  have hn := (ncard_eq_zero (h.ordinary.finite h.regular)).mp hc
  intro t ht
  by_contra hh
  have hm : t ∈ times G 0 1 := ⟨ht,hh⟩
  rw [hn] at hm
  exact hm.elim

end Relative
end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.relative
#print axioms SphereQ.FullGP.Relative.preserves_free
