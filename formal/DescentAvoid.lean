import DescentData
import Access

/-!
# Replacing a puncture by a nearby common omission

The puncture of a pointed homotopy may initially belong to a central
axis, even at its center. Choose one nearby point missing all eight
axis traces. Compactness keeps the original homotopy away from a small
ball around the puncture after retiming through the unit interval.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ
open Attachments (Kit Fits Valid Represents)
open Tubes (Width)

namespace Descent
variable {u : U} {f g : Map} {a b : Y} {K N : Kit} {j k : Width} {x y z : C}

open MeasureTheory
open Tubes (J)

def trace (F : Movie) := uncurry F '' (Icc (0:ℝ) 1 ×ˢ (univ : Set S))

theorem trace_compact {F : Movie} (h : Smooth F) : IsCompact (trace F) :=
  (isCompact_Icc.prod isCompact_univ).image h.cont

theorem trace_join {F : Movie} (h : Allowed u F) (ha : a ∉ trace F) :
    Joined {a}ᶜ (F 0) (F 1) := by
  let G : Movie := fun t => F (Real.smoothTransition t)
  refine ⟨G,⟨h.smooth.retime Real.smoothTransition.contDiff,fun t => ?_⟩,
    by simp [G],by simp [G]⟩
  have hh := h.good (Real.smoothTransition t)
  refine ⟨hh.imm,hh.free,fun x => ?_⟩
  intro he
  exact ha ⟨(Real.smoothTransition t,x),⟨Tubes.clock_mem _,mem_univ _⟩,he⟩

theorem trace_omit (h : Joined univ f g) : ∃ a : Y, Joined {a}ᶜ f g := by
  obtain ⟨F,hF,rfl,rfl⟩ := h
  have h : ¬ (univ : Set Y) ⊆ trace F := by
    intro hb
    have hc := trace_compact hF.smooth
    rw [univ_subset_iff.mp hb] at hc
    exact noncompact_univ Y hc
  obtain ⟨a,_,ha⟩ := not_subset.mp h
  exact ⟨a,trace_join hF ha⟩

def Misses (K : Kit) (a : Y) : Prop := ∀ i : J, ∀ q : ℝ, K.tube i (q,0) ≠ a

theorem miss_ae (h : Valid univ f K) (a : Y) :
    ∀ᵐ d ∂(Measure.addHaar : Measure Y), Misses K (a+d) := by
  apply ae_all_iff.mpr
  intro i
  let G : ℝ × Y → Y := fun z => a + z.2 - K.tube i (z.1,0)
  have hs : ContDiff ℝ ∞ G := (contDiff_const.add contDiff_snd).sub
    ((h.smooth i).comp (contDiff_fst.prodMk contDiff_const))
  have hd : Module.finrank ℝ ℝ < Module.finrank ℝ Y := by simp [Y,Module.finrank_prod]
  filter_upwards [Access.no_values hs hd] with d hu
  intro q he
  refine hu q (Access.affine_onto hs ?_) (sub_eq_zero.mpr he.symm)
  intro v
  exact ⟨v,fun r => by unfold G;dsimp;abel⟩

theorem valid_pointed (h : Valid univ f K) (ha : Misses K a) : Valid {a}ᶜ f K := by
  have h0 : K.center ≠ a := by
    obtain ⟨r,hr,hg⟩ := h.straight
    obtain ⟨T,_,ht⟩ := hg 0
    have hh := ht 0 (by simpa using hr.le) (by simpa using hr.le)
    rw [map_zero] at hh
    exact fun he => ha 0 0 (hh.trans he)
  exact ⟨h.stop_pos,h.rim_pos,h.smooth_foot,h.regular_foot,h.disjoint,h.smooth,h.rank,
    h.base,h.straight,h0,h.clear,h.away,fun z => ha z.val.1 z.val.2,h.compatible⟩

theorem trace_away {F : Movie} (h : Allowed {a}ᶜ F) : a ∉ trace F := by
  rintro ⟨⟨t,x⟩,_,he⟩
  exact (h.good t).inside x he

theorem near_common (h : Joined {a}ᶜ f g) (hk : Valid univ f K) (hn : Valid univ g N) :
    ∃ b : Y, Good {b}ᶜ f ∧ Good {b}ᶜ g ∧ Joined {b}ᶜ f g ∧
      Valid {b}ᶜ f K ∧ Valid {b}ᶜ g N ∧
      JoinedIn (range f)ᶜ b a ∧ JoinedIn (range g)ᶜ b a := by
  obtain ⟨F,hF,rfl,rfl⟩ := h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((trace_compact hF.smooth).isClosed.isOpen_compl.mem_nhds (trace_away hF))
  have he : ∀ᶠ d in 𝓝 (0:Y), a+d ∈ ball a r := by
    have ht : ContinuousAt (fun d : Y => a + d) 0 := continuousAt_const.add continuousAt_id
    exact ht.eventually (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x:=a) hr))
  obtain ⟨d,⟨hd,hd'⟩,hm⟩ := Access.small_choice ((miss_ae hk a).and (miss_ae hn a)) he
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Good {a+d}ᶜ (F t) ∧ JoinedIn (range (F t))ᶜ (a+d) a := by
    have hsub : ball a r ⊆ (range (F t))ᶜ := by
      rintro _ hy ⟨x,rfl⟩
      exact hb hy ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩
    have hj := ((convex_ball a r).isPathConnected ⟨_,hm⟩).joinedIn _ hm _ (mem_ball_self hr)
    exact ⟨⟨(hF.good t).imm,(hF.good t).free,fun x h => hsub hm ⟨x,h⟩⟩,hj.mono hsub⟩
  have h0 := hh 0 ⟨le_rfl,zero_le_one⟩
  have h1 := hh 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨a+d,h0.1,h1.1,trace_join hF (hb hm),valid_pointed hk hd,valid_pointed hn hd',
    h0.2,h1.2⟩

end Descent
end SphereQ
end
