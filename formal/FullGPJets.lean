import FullGPWeights

/-! # Simultaneous time and source derivatives of a coefficient variation -/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation offset)
open Access (values)

variable {b : Coefficients} {F : Movie} {k : ℕ}

def drift (b : Coefficients) (c : S) (z : Patch) : Y :=
  cutoff z.1 • offset b z.1 (param c z.2).val

theorem drift_joint (c : S) : ContDiff ℝ ∞ (fun w : Patch × Coefficients => drift w.2 c w.1) := by
  have hs : ContDiff ℝ ∞ (fun w : Patch × Coefficients => values c w.1.2) :=
    (feature_patch c).comp contDiff_fst.snd
  exact (cutoff_smooth.comp contDiff_fst.fst).smul
    ((contDiff_snd.fst.clm_apply hs).add (contDiff_fst.fst.smul (contDiff_snd.snd.clm_apply hs)))

theorem drift_smooth (b : Coefficients) (c : S) : ContDiff ℝ ∞ (drift b c) :=
  (drift_joint c).comp (f:=fun z => (z,b)) (contDiff_id.prodMk contDiff_const)

theorem vary_chart (hf : Smooth F) (c : S) : ContDiff ℝ ∞
    (fun w : Patch × Coefficients => variation F w.2 w.1.1 (param c w.1.2)) :=
  ((spatial_smooth hf c).comp contDiff_fst).add (drift_joint c)

theorem drift_line (F : Movie) (c : S) (d b : Coefficients) (z : Patch) (s : ℝ) :
    variation F (d+s • b) z.1 (param c z.2) =
      variation F d z.1 (param c z.2) + s • drift b c z := by
  simp only [variation,Trace.offset_line,smul_add,drift,unit]
  rw [smul_comm (cutoff z.1) s,add_assoc]

theorem drift_deriv (t : ℝ) (c : S) (q : P) (B C : Coeff) (hb : B (values c q) = 0) :
    let b : Coefficients := (B-t • C,C)
    drift b c (t,q) = 0 ∧
      ∀ v : Patch, fderiv ℝ (drift b c) (t,q) v = cutoff t •
        (B (fderiv ℝ (values c) q v.2) + v.1 • C (values c q)) := by
  let b : Coefficients := (B-t • C,C)
  have hm : b.1 + t • b.2 = B := sub_add_cancel _ _
  have hz : b.1 (values c q) + t • b.2 (values c q) = 0 :=
    (DFunLike.congr_fun hm (values c q)).trans hb
  refine ⟨(congrArg (cutoff t • ·) hz).trans (smul_zero _),fun v => ?_⟩
  have hs : ContDiff ℝ ∞ (values c) := feature_patch c
  have hd := (hs.differentiable (by simp) q).hasFDerivAt.comp (t,q)
    (f:=Prod.snd) hasFDerivAt_snd
  have hj := (b.1.hasFDerivAt.comp (t,q) hd).add
    (hasFDerivAt_fst.smul (b.2.hasFDerivAt.comp (t,q) hd))
  have hg := ((cutoff_smooth.differentiable (by simp) t).hasFDerivAt.comp
    (t,q) (f:=Prod.fst) hasFDerivAt_fst).smul hj
  rw [show fderiv ℝ (drift b c) (t,q) = _ from hg.fderiv]
  change cutoff t • (b.1 (fderiv ℝ (values c) q v.2) +
    (t • b.2 (fderiv ℝ (values c) q v.2) + v.1 • b.2 (values c q))) +
    fderiv ℝ cutoff t v.1 • (b.1 (values c q) + t • b.2 (values c q)) = _
  rw [hz,smul_zero,add_zero,← add_assoc]
  exact congrArg (cutoff t • ·) (congrArg (· + v.1 • C (values c q))
    (DFunLike.congr_fun hm (fderiv ℝ (values c) q v.2)))

theorem first_jets (hk : 1 ≤ k) (hk' : k ≤ 2)
    {c : Fin (k+1) → S} {q : Fin (k+1) → P} (hi : Injective (fun i => param (c i) (q i)))
    {t : ℝ} (ht : t ∈ OpenI) (T : Fin (k+1) → Patch →L[ℝ] Y) :
    ∃ b : Coefficients, (∀ i, drift b (c i) (t,q i) = 0) ∧
      ∀ i, fderiv ℝ (drift b (c i)) (t,q i) = T i := by
  let J := ContinuousLinearMap.inr ℝ ℝ P
  let e : Patch := (1,0)
  let r := (cutoff t)⁻¹
  obtain ⟨B,hB,hd⟩ := spatial_jets hk hk' hi (fun i => r • (T i).comp J)
  obtain ⟨C,hC⟩ := interpolation (by omega) hi (fun i => r • T i e)
  have hC' (i) : C (values (c i) (q i)) = r • T i e := hC i
  refine ⟨(B-t • C,C),fun i => (drift_deriv t _ _ _ _ (hB i)).1,fun i => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [(drift_deriv t _ _ _ _ (hB i)).2 v,hd,hC',smul_apply,ContinuousLinearMap.comp_apply,
    smul_comm v.1 r,← smul_add,smul_inv_smul₀ (cutoff_pos ht).ne',
    ← map_smul,← map_add]
  exact congrArg (T i) (by simp [e,J])

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.first_jets
