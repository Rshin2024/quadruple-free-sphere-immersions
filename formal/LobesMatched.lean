import LobesPerturb

/-!
# Identical event times and ordinary traces

After the common perturbation, every member of a fourfold fibre lies
in the open cap on which the families are literally equal. Thus their
entire fibres, time derivatives and spatial tangent planes agree at
each such event. We need to achieve transversality only for the first
family.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology Function
open ChartMovie.Crossing (Patch World Levels traceMap onPatch)
open GP (vary tilted Coeff Tilt)
open scoped ContDiff Manifold

variable {A B : Movie} {t : ℝ} {p : Fin 4 → S} {Z : Y} {M : World →L[ℝ] Levels}

theorem trace_agree (h : Matched A B) {x : S} (hx : 0 < lat x) (t : ℝ) (Z : Y) :
    traceMap (onPatch (based B t Z) (param x)) =ᶠ[𝓝 0]
      traceMap (onPatch (based A t Z) (param x)) := by
  have hc : Continuous (fun z : Patch => lat (param x z.2)) :=
    lat_cont.comp ((param_smooth x).continuous.comp continuous_snd)
  have h0 : 0 < lat (param x (0:Patch).2) := by simpa using hx
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h0)] with z hz
  simp only [traceMap,onPatch,based,h _ _ hz]

theorem Matched.ordinary (h : Matched A B) (ha : Concentrated A) (hb : Concentrated B)
    (ht : t ∈ Icc (0:ℝ) 1) (ho : Ordinary A t Z p M) : Ordinary B t Z p M := by
  have hp : Coincidence (A t) p Z := ⟨ho.distinct,ho.value⟩
  have hp' := h.coincidence ha ht hp
  refine ⟨hp'.1,hp'.2,?_,?_,?_,ho.independent,ho.triples⟩
  · intro x hx
    exact ho.full x ((h t x (hb t ht p Z hp' x hx)).trans hx)
  · intro Y hY q hq he
    exact ho.other Y hY q hq (h.symm.coincidence hb ht ⟨hq,he⟩).2
  · intro i v
    have he := trace_agree h (ha t ht p Z hp (p i) (hp.2 i)) t Z
    rw [he.fderiv_eq]
    exact ho.normal i v

theorem Matched.transverse (h : Matched A B) (ha : Concentrated A) (hb : Concentrated B)
    (ht : TransverseOn A 0 1) : TransverseOn B 0 1 := by
  intro s hs
  obtain ⟨Z,p,M,ho⟩ := ht s ((h.times ha hb).symm ▸ hs)
  exact ⟨Z,p,M,h.ordinary ha hb hs.1 ho⟩

theorem matched_perturbation :
    ∃ A B : Movie, Regular A ∧ Regular B ∧
      A 0 = splitMap ∧ A 1 = firstMixed ∧ B 0 = secondMixed ∧ B 1 = smoothMap ∧
      TransverseOn A 0 1 ∧ TransverseOn B 0 1 ∧ times A 0 1 = times B 0 1 := by
  obtain ⟨F,G,hF,hG,h⟩ := paired_paths
  have hm : Matched F G := h
  have hr := GP.vary_regular hG.regular
  have hp := hr.and ((hF.concentrated split_good).and (hG.concentrated second_good))
  obtain ⟨C,⟨hB,ha,hb⟩,hA,_,h4,h5⟩ :=
    GP.polynomial_step hF.regular isOpen_univ (fun _ _ => mem_univ _) _ hp
  have hA0 : vary F C 0 = splitMap := (GP.vary_off F C (by simp : (0:ℝ) ∉ Ioo (0:ℝ) 1)).trans hF.left
  have hA1 : vary F C 1 = firstMixed := (GP.vary_off F C (by simp : (1:ℝ) ∉ Ioo (0:ℝ) 1)).trans hF.right
  have hB0 : vary G C 0 = secondMixed := (GP.vary_off G C (by simp : (0:ℝ) ∉ Ioo (0:ℝ) 1)).trans hG.left
  have hB1 : vary G C 1 = smoothMap := (GP.vary_off G C (by simp : (1:ℝ) ∉ Ioo (0:ℝ) 1)).trans hG.right
  have hs : GP.Stage (vary F C) := ⟨hA,by rw [hA0]; exact split_good.free,
    by rw [hA1]; exact first_good.free,h4,h5⟩
  obtain ⟨b,hsafe,hprep⟩ := hs.prepare (GP.safe_near hB.1)
  have hma := (hm.polynomial C).tilt b
  have hca := ha.tilt hA.1 hprep.safe
  have hcb := hb.tilt hB.1 hsafe
  have htr := hprep.transverse hs
  exact ⟨_,_,hprep.safe.regular hA,hsafe.regular hB,
    (hprep.safe.tilted_off (by simp : (0:ℝ) ∉ Ioo (0:ℝ) 1)).trans hA0,
    (hprep.safe.tilted_off (by simp : (1:ℝ) ∉ Ioo (0:ℝ) 1)).trans hA1,
    (hsafe.tilted_off (by simp : (0:ℝ) ∉ Ioo (0:ℝ) 1)).trans hB0,
    (hsafe.tilted_off (by simp : (1:ℝ) ∉ Ioo (0:ℝ) 1)).trans hB1,
    htr,hma.transverse hca hcb htr,hma.times hca hcb⟩

end SphereQ.Lobes
