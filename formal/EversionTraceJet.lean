import EversionTraceVary

/-!
# Prescribing the whole first jet of the difference of two values
-/
noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold
namespace SphereQ.Trace
open GP

def increments (F : Movie) (w : E × Coefficients) := delta (extend F w.2) w.1
def extra (F : Movie) (w : Three × Coefficients) :=
  (increments F (w.1.1,w.2), extend F w.2 (left w.1.1) - extend F w.2 (third w.1))

theorem increments_smooth {F : Movie} (hf : Smooth F) (a : E) (ha : a ∈ space)
    (d : Coefficients) : ContDiffAt ℝ ∞ (increments F) (a,d) := by
  have hs (p : E →L[ℝ] World) (hp : (p a).2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun w : E × Coefficients => extend F w.2 (p w.1)) (a,d) :=
    (extend_smooth hf (p a) hp d).comp (a,d) (f:=fun w => (p w.1,w.2))
      (((p.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  exact (hs left ha.2.1).sub (hs right ha.2.2.1)

theorem extra_smooth {F : Movie} (hf : Smooth F) (b : Three) (hb : b ∈ space₃)
    (d : Coefficients) : ContDiffAt ℝ ∞ (extra F) (b,d) := by
  have hs {p : Three → World} (hp : ContDiff ℝ ∞ p) (hn : (p b).2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun w : Three × Coefficients => extend F w.2 (p w.1)) (b,d) :=
    (extend_smooth hf (p b) hn d).comp (b,d) (f:=fun w => (p w.1,w.2))
      (((hp.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  exact ((increments_smooth hf _ hb.1 d).comp (b,d) (f:=fun w => (w.1.1,w.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
    ((hs (left.contDiff.comp contDiff_fst) hb.1.2.1).sub (hs third_smooth hb.2.1))

theorem increments_line (F : Movie) (d b : Coefficients) (r : ℝ) (a : E) :
    increments F (a,d+r • b) = increments F (a,d) + r • delta (perturb b) a := by
  simp only [increments,delta,extend_line,smul_sub]
  abel

theorem prescribe {t : ℝ} (ht : t ∈ I) {n : ℕ} (hn : n ≤ 5) {p : Fin n → V}
    (hu : ∀ i, ν (p i) = 0) (hp : Injective p) (v : Fin n → V) :
    ∃ b : Coefficients, ∀ i, perturb b (t,p i) = v i := by
  let q := radial ∘ p
  have hq : Injective q := fun i j h =>
    hp ((ν_radial (hu i)).symm.trans ((congrArg unit h).trans (ν_radial (hu j))))
  obtain ⟨B,hB⟩ := interpolation hn hq (fun i => (cutoff t)⁻¹ • coordinates (v i))
  refine ⟨(B,0),fun i => ?_⟩
  have he : B (feature (p i)) = (cutoff t)⁻¹ • coordinates (v i) := by
    rw [← hB i,show (q i).val = p i from ν_radial (hu i)]
  simp [perturb,offset,he,smul_inv_smul₀ (cutoff_pos ht).ne']

theorem value_control (F : Movie) {a : E} (ha : a ∈ space) (he : norms a = 0)
    (d : Coefficients) : Values (increments F) a d := by
  intro z
  have hp : Injective (![a.2.1,a.2.2] : Fin 2 → V) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha.2.2.2,ha.2.2.2.symm]
  have hu : ∀ i : Fin 2, ν (![a.2.1,a.2.2] i) = 0 := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  obtain ⟨b,hb⟩ := prescribe ha.1 (by decide) hu hp ![z,0]
  have hz : delta (perturb b) a = z := by
    have h₀ : perturb b (left a) = z := hb 0
    have h₁ : perturb b (right a) = 0 := hb 1
    rw [delta,h₀,h₁,sub_zero]
  exact ⟨b,fun r => by rw [increments_line,hz]⟩

theorem triple_control (F : Movie) {a : Three} (ha : a ∈ space₃) (he : norms a.1 = 0)
    (he' : ν a.2 = 0) (d : Coefficients) : Values (extra F) a d := by
  rintro ⟨z,w⟩
  let p := ![a.1.2.1,a.1.2.2,a.2]
  have hp : Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p,ha.1.2.2.2,ha.1.2.2.2.symm,ha.2.2.1,ha.2.2.1.symm,ha.2.2.2,ha.2.2.2.symm]
  have hu : ∀ i, ν (p i) = 0 := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · exact he'
  obtain ⟨b,hb⟩ := prescribe ha.1.1 (by decide) hu hp ![0,-z,-w]
  have h₀ : perturb b (left a.1) = 0 := hb 0
  have h₁ : perturb b (right a.1) = -z := hb 1
  have h₂ : perturb b (third a) = -w := hb 2
  refine ⟨b,fun r => ?_⟩
  simp only [extra,increments_line,delta,extend_line,h₀,h₁,h₂,sub_neg_eq_add,
    zero_add,smul_zero,smul_neg,add_zero,Prod.smul_mk,Prod.mk_add_mk]
  congr 1
  abel

theorem offset_deriv (b : Coefficients) (w u : World) :
    fderiv ℝ (fun y : World => offset b y.1 y.2) w u =
      (b.1 + w.1 • b.2) (fderiv ℝ feature w.2 u.2) + u.1 • b.2 (feature w.2) := by
  have hf := (feature_smooth.differentiable (by simp) w.2).hasFDerivAt.comp w hasFDerivAt_snd
  have hd := (b.1.hasFDerivAt.comp w hf).add
    (hasFDerivAt_fst.smul (b.2.hasFDerivAt.comp w hf))
  rw [show fderiv ℝ (fun y : World => offset b y.1 y.2) w = _ from hd.fderiv]
  simp [add_assoc]

theorem perturb_deriv {b : Coefficients} {w : World}
    (hz : offset b w.1 w.2 = 0) (u : World) :
    fderiv ℝ (perturb b) w u =
      cutoff w.1 • vector ((b.1 + w.1 • b.2) (fderiv ℝ feature w.2 u.2) +
        u.1 • b.2 (feature w.2)) := by
  have hs : ContDiff ℝ ∞ (fun y : World => offset b y.1 y.2) :=
    offset_smooth.comp (f:=fun y => (y,b)) (contDiff_id.prodMk contDiff_const)
  have hd := ((cutoff_smooth.differentiable (by simp) w.1).hasFDerivAt.comp w hasFDerivAt_fst).smul
    (vector.hasFDerivAt.comp w (hs.differentiable (by simp) w).hasFDerivAt)
  rw [show fderiv ℝ (perturb b) w = _ from hd.fderiv]
  simp [hz,offset_deriv]


theorem change_at_two {x y : V} (hx : ν x = 0) (hy : ν y = 0) (hne : x ≠ y)
    (S T : V →L[ℝ] Y) (a : Y) :
    ∃ B C : Coeff, B (feature x) = 0 ∧ B (feature y) = 0 ∧
      (∀ v, B (fderiv ℝ feature x v) = S v) ∧ (∀ v, B (fderiv ℝ feature y v) = T v) ∧
      C (feature x) = a ∧ C (feature y) = 0 := by
  have hn : radial x ≠ radial y := fun h =>
    hne ((ν_radial hx).symm.trans ((congrArg unit h).trans (ν_radial hy)))
  obtain ⟨B,h₀,h₁,h₂,h₃⟩ := Access.isolate hn S
  obtain ⟨B',h₀',h₁',h₂',h₃'⟩ := Access.isolate hn.symm T
  have hp : Injective (![radial x,radial y] : Fin 2 → SphereQ.S) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn,hn.symm]
  obtain ⟨C,hC⟩ := interpolation (by decide) hp ![a,0]
  have hh : (radial x).val = x := ν_radial hx
  have ht : (radial y).val = y := ν_radial hy
  rw [← hh,← ht]
  exact ⟨B+B',C,by simp [h₀,h₁'],by simp [h₁,h₀'],fun v => by simp [h₂,h₃'],
    fun v => by simp [h₃,h₂'],hC 0,hC 1⟩

theorem jet_control (F : Movie) {a : E} (ha : a ∈ space) (he : norms a = 0)
    (d : Coefficients) : Jets (increments F) a d := by
  intro T
  let J := (cutoff a.1)⁻¹ • coordinates.comp T
  let X₁ := (ContinuousLinearMap.inr ℝ ℝ (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let X₂ := (ContinuousLinearMap.inr ℝ ℝ (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  let e : E := (1,0,0)
  obtain ⟨B,C,hx,hy,hx',hy',hm,hn⟩ := change_at_two (x:=a.2.1) (y:=a.2.2)
    (congrArg Prod.fst he) (congrArg Prod.snd he) ha.2.2.2
    (J.comp X₁) (-(J.comp X₂)) (J e)
  let b : Coefficients := (B-a.1 • C,C)
  have hb : b.1 + a.1 • b.2 = B := sub_add_cancel _ _
  have hz : offset b a.1 a.2.1 = 0 := by
    exact (DFunLike.congr_fun hb (feature a.2.1)).trans hx
  have hw : offset b a.1 a.2.2 = 0 := by
    exact (DFunLike.congr_fun hb (feature a.2.2)).trans hy
  have hz₁ : perturb b (left a) = 0 := by
    change cutoff a.1 • vector (offset b a.1 a.2.1) = 0
    rw [hz,map_zero,smul_zero]
  have hz₂ : perturb b (right a) = 0 := by
    change cutoff a.1 • vector (offset b a.1 a.2.2) = 0
    rw [hw,map_zero,smul_zero]
  refine ⟨b,delta (perturb b),by rw [delta,hz₁,hz₂,sub_self],?_,
    fun y t => increments_line F d b t y⟩
  have hs := perturb_fixed b |>.differentiable (by simp)
  have hd := ((hs (left a)).hasFDerivAt.comp a left.hasFDerivAt).sub
    ((hs (right a)).hasFDerivAt.comp a right.hasFDerivAt)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    perturb_deriv (w:=left a) hz,perturb_deriv (w:=right a) hw]
  change cutoff a.1 • vector ((b.1+a.1 • b.2) (fderiv ℝ feature a.2.1 u.2.1) +
      u.1 • C (feature a.2.1)) -
    cutoff a.1 • vector ((b.1+a.1 • b.2) (fderiv ℝ feature a.2.2 u.2.2) +
      u.1 • C (feature a.2.2)) = T u
  rw [hb,hx',hy',hm,hn,smul_zero,add_zero,neg_apply,map_neg,smul_neg,sub_neg_eq_add]
  have hu : X₁ u.2.1 + u.1 • e + X₂ u.2.2 = u := by
    ext <;> simp [X₁,X₂,e]
  rw [← smul_add,← map_add]
  change cutoff a.1 • vector (J (X₁ u.2.1) + u.1 • J e + J (X₂ u.2.2)) = _
  rw [← map_smul J,← map_add J,← map_add J,hu]
  simp [J,smul_inv_smul₀ (cutoff_pos ha.1).ne']

end SphereQ.Trace
end
#print axioms SphereQ.Trace.jet_control
