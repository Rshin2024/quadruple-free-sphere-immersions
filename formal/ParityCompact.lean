import ParitySmooth

/-! # Compactness of the locus of actual quadruples on a regular square -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

abbrev Four := Fin 4 → S
abbrev Raw := Params × Four

def coincidenceSet (H : Sheet) : Set Raw :=
  {z | Coincidence (H z.1) z.2 (H z.1 (z.2 0))}

def record (H : Sheet) (z : Raw) : E :=
  (z.1.1,z.1.2,unit ∘ z.2,H z.1 (z.2 0))

variable {H : Sheet} {h : Height} {F G : Movie} {z : E}

theorem coincidence_closed (hd : Deformation F G H) :
    IsClosed (coincidenceSet H) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,p⟩ hp
  let w := fun (i : Fin 4) (z : Raw) => H z.1 (z.2 i)
  have heval (i : Fin 4) : Continuous (fun z : Raw => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hc (i) : Continuous (w i) := hd.smooth.continuous.comp (continuous_fst.prodMk (heval i))
  by_cases hi : Injective p
  · have hn : ∃ i, w i (t,p) ≠ w 0 (t,p) := by
      by_contra! hall
      exact hp ⟨hi,hall⟩
    obtain ⟨i,hne⟩ := hn
    filter_upwards [(((hc i).continuousAt (x:=(t,p))).ne_iff_eventually_ne
      (hc 0).continuousAt).mp hne] with z hz
    exact fun h => hz (h.2 i)
  unfold Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hne⟩ := hi
  obtain ⟨B,hB,hinj⟩ := (sheet_first hd).patch (t:=t) (hd.rank _) (p i)
  have hBj : B ∈ 𝓝 (p j) := hij ▸ hB
  filter_upwards [(continuous_fst.continuousAt (x:=(t,p))).eventually hinj,
    ((heval i).continuousAt (x:=(t,p))).preimage_mem_nhds hB,
    ((heval j).continuousAt (x:=(t,p))).preimage_mem_nhds hBj] with z hz hx hy
  exact fun he => hne (he.1 (hz hx hy ((he.2 i).trans (he.2 j).symm)))

theorem record_cont (hd : Deformation F G H) : Continuous (record H) :=
  continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
    ((continuous_pi fun i => unit_smooth.continuous.comp ((continuous_apply i).comp
      continuous_snd)).prodMk (hd.smooth.continuous.comp
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))))

theorem record_facts {v : Raw} (hv : v ∈ coincidenceSet H) :
    record H v ∈ region ∧ residual H (record H v) = 0 := by
  refine ⟨⟨fun i => ne_zero_of_mem_unit_sphere (v.2 i),
    Subtype.val_injective.comp hv.1⟩,?_⟩
  funext i
  have he : H v.1 (v.2 i) = H v.1 (v.2 0) := hv.2 i
  change (‖unit (v.2 i)‖^2-1,H v.1 (radial (unit (v.2 i))) - H v.1 (v.2 0)) = (0,0)
  rw [radial_unit,he,show ‖unit (v.2 i)‖ = 1 from unit_length _]
  simp

theorem record_inverse (hr : z ∈ region) (he : residual H z = 0) :
    ((z.1,z.2.1),nodes z) ∈ coincidenceSet H ∧
    record H ((z.1,z.2.1),nodes z) = z := by
  obtain ⟨hp,hq,hh⟩ := project hr he
  exact ⟨⟨hq,fun i => (hh i).trans (hh 0).symm⟩,Prod.ext rfl
    (Prod.ext rfl (Prod.ext (funext hp) (hh 0)))⟩

theorem compact_block (hd : Deformation F G H) (hg : Generic H h) :
    IsCompact (block H h) := by
  let T : Set Raw := ((I ×ˢ I) ×ˢ univ) ∩ coincidenceSet H
  have ht : IsCompact T :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).inter_right (coincidence_closed hd)
  have hh : IsClosed {z | ∀ i, 0 ≤ tests h i z} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (smooth_tests hg i).continuous
  have eq : block H h = record H '' T ∩ {z | ∀ i, 0 ≤ tests h i z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hr,he,ha,hb,_⟩ := mem_block.mp hz
      obtain ⟨hv,hh'⟩ := record_inverse hr he
      exact ⟨⟨_,⟨⟨⟨ha,hb⟩,mem_univ _⟩,hv⟩,hh'⟩,hz.2.2⟩
    rintro ⟨⟨v,hv,rfl⟩,he⟩
    obtain ⟨hr,hf⟩ := record_facts hv.2
    exact ⟨hr,hf,he⟩
  rw [eq]
  exact (ht.image (record_cont hd)).inter_right hh

end SphereQ.Parity
end
#print axioms SphereQ.Parity.compact_block
