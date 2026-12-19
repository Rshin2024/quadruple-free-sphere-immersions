import FullGPEnds
import FullGPFour

/-!
# Compactness of the ordered configurations

A noncoincident tuple has a neighbourhood without coincident tuples
even when some of its source entries agree. In that case the old
immersion supplies a common injective patch for nearby maps.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {F : Movie} {n : ℕ}

theorem avoid_near {T : Type} [TopologicalSpace T] {g : T → Surface}
    (hg : FirstOrder g) {t : T} (hf : Imm (g t).map) {p : Fin n → S}
    (hn : 0 < n) (h : ¬∃ y, Meets (g t).map p y) :
    ∀ᶠ w : T × (Fin n → S) in 𝓝 (t,p), ¬∃ y, Meets (g w.1).map w.2 y := by
  let X := T × (Fin n → S)
  have hc (i : Fin n) : Continuous (fun z : X => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  by_cases hp : Injective p
  · let a : Fin n := ⟨0,hn⟩
    have he : ∃ i, (g t).map (p i) ≠ (g t).map (p a) := by
      by_contra! hh
      exact h ⟨_,hp,hh⟩
    obtain ⟨i,hi⟩ := he
    have hv (i : Fin n) : Continuous (fun z : X => (g z.1).map (z.2 i)) :=
      hg.value.comp (continuous_fst.prodMk (hc i))
    filter_upwards [(((hv i).continuousAt (x:=(t,p))).ne_iff_eventually_ne
      (hv a).continuousAt).mp hi] with w hw
    rintro ⟨_,_,he⟩
    exact hw ((he i).trans (he a).symm)
  unfold Injective at hp
  push Not at hp
  obtain ⟨i,j,hij,hne⟩ := hp
  obtain ⟨B,hB,hi⟩ := hg.patch hf (p i)
  have hB' : B ∈ 𝓝 (p j) := hij ▸ hB
  filter_upwards [(continuous_fst.tendsto (t,p)).eventually hi,
    ((hc i).continuousAt (x:=(t,p))).preimage_mem_nhds hB,
    ((hc j).continuousAt (x:=(t,p))).preimage_mem_nhds hB'] with w hw hx hy
  rintro ⟨_,hp',he⟩
  exact hne (hp' (hw hx hy ((he i).trans (he j).symm)))

theorem compact_ordered (hf : Regular F) (hn : 0 < n) : IsCompact (ordered F n) := by
  have hc : IsClosed {z : Configuration n | ∃ y, Meets (F z.1) z.2 y} :=
    isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun w h =>
      avoid_near (firstOrder_of_continuous (slices_continuous hf.1)) (t:=w.1)
        (p:=w.2) (hf.2 _) hn h
  apply (isCompact_Icc.prod isCompact_univ).of_isClosed_subset _
    (fun z hz => ⟨hz.1,mem_univ z.2⟩)
  exact (isClosed_Icc.preimage continuous_fst).inter hc

theorem orders (hf : Regular F) (h0 : Free (F 0)) (h1 : Free (F 1))
    (ha : Access.Generic (F 0)) (hb : Access.Generic (F 1))
    (hr : Interior F n) (hlo : 2 ≤ n) (hhi : n ≤ 4) : Locus F n where
  compact := compact_ordered hf (by omega)
  smooth := system_smooth hf.1
  interior := hr
  start := end_rank (hf.2 _) ha h0 hlo hhi
  finish := end_rank (hf.2 _) hb h1 hlo hhi
  dimension := by
    rw [data_dim,equations_dim]
    omega

theorem generic (hf : Regular F) (h0 : Free (F 0)) (h1 : Free (F 1))
    (ha : Access.Generic (F 0)) (hb : Access.Generic (F 1))
    (ht : TransverseOn F 0 1) (hp : Interior F 2) (hq : Interior F 3) : Generic F := by
  refine ⟨hf,h0,h1,ha,hb,?_,no_five_of_ordinary ht,ht⟩
  intro n hl hu
  apply orders hf h0 h1 ha hb _ hl hu
  interval_cases n
  · exact hp
  · exact hq
  · exact four_interior hf ht

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.generic
