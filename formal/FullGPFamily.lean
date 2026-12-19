import FullGPJets
import FullGPReduced

/-!
# Polynomial perturbation families in product charts

The same coefficient space supplies the values needed for the
fourth and fifth incidence systems and the independent first jets
needed for all lower systems.
-/
noncomputable section
open Set Function Filter Module MeasureTheory ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation)

abbrev μ : Measure Coefficients := Measure.addHaar

variable {F : Movie} {n k : ℕ}

def parametric (F : Movie) (c : Fin n → S) (w : Data n × Coefficients) :=
  system (variation F w.2) c w.1

theorem parametric_smooth (hf : Smooth F) (c : Fin n → S) :
    ContDiff ℝ ∞ (parametric F c) := by
  apply contDiff_pi.mpr
  intro i
  have hs : ContDiff ℝ ∞ (fun w : Data n × Coefficients => ((w.1.1,w.1.2.1 i),w.2)) :=
    (contDiff_fst.fst.prodMk ((contDiff_apply ℝ P i).comp contDiff_fst.snd.fst)).prodMk contDiff_snd
  exact ((vary_chart hf (c i)).comp hs).sub contDiff_fst.snd.snd

theorem choose_values (hn : n ≤ 5) {c : Fin n → S} {z : Data n}
    (ht : z.1 ∈ OpenI) (hp : Injective (points c z)) (v : Equations n) :
    ∃ b : Coefficients, ∀ i, drift b (c i) (z.1,z.2.1 i) = v i := by
  obtain ⟨B,hB⟩ := interpolation hn hp (fun i => (cutoff z.1)⁻¹ • v i)
  refine ⟨(B,0),fun i => ?_⟩
  change cutoff z.1 • (B (feature (points c z i).val) + z.1 • (0:Coeff)
    (feature (points c z i).val)) = _
  rw [hB]
  simp [smul_inv_smul₀ (cutoff_pos ht).ne']

theorem line_onto {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : X × Coefficients → Y}
    (hs : ContDiff ℝ ∞ H) {x : X} {d : Coefficients}
    (hv : ∀ v, ∃ b : Coefficients, ∀ s : ℝ, H (x,d+s • b) = H (x,d) + s • v) :
    Surjective (fderiv ℝ H (x,d)) := by
  intro v
  obtain ⟨b,hb⟩ := hv v
  have h := ((hs.differentiable (by simp) (x,d)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (Boundary.line_deriv d b)) (by simp))
  exact ⟨(0,b),h.unique ((Boundary.line_deriv (H (x,d)) v).congr_of_eventuallyEq
    (Eventually.of_forall hb))⟩

theorem upper_ae (hf : Smooth F) (h₄ : 4 ≤ n) (h₅ : n ≤ 5) :
    ∀ᵐ d ∂μ, RegularSystems (variation F d) n := by
  have hd : finrank ℝ (Data n) ≤ finrank ℝ (Equations n) := by
    rw [data_dim,equations_dim]
    omega
  unfold RegularSystems
  apply ae_all_iff.mpr
  intro b
  let c := origin ∘ b
  have hs := parametric_smooth hf c
  filter_upwards [Boundary.regular_ae isOpen_univ hs.contDiffOn hd] with d h
  intro z ht hp he
  apply h z (mem_univ _) he
  apply line_onto hs
  intro v
  obtain ⟨B,hB⟩ := choose_values h₅ ht hp v
  refine ⟨B,fun s => ?_⟩
  funext i
  have hv := drift_line F (c i) d B (z.1,z.2.1 i) s
  rw [hB] at hv
  change variation F (d+s • B) z.1 (param (c i) (z.2.1 i)) - z.2.2 =
    variation F d z.1 (param (c i) (z.2.1 i)) - z.2.2 + s • v i
  rw [hv]
  abel

def lower (F : Movie) (c : Fin (k+1) → S) (w : Variables (k+1) × Coefficients) :=
  reduced (variation F w.2) c w.1

theorem lower_smooth (hf : Smooth F) (c : Fin (k+1) → S) :
    ContDiff ℝ ∞ (lower F c) := by
  suffices hs : ContDiff ℝ ∞ (fun w : Variables (k+1) × Coefficients =>
      rows (variation F w.2) c w.1) from (remove k).contDiff.comp hs
  apply contDiff_pi.mpr
  intro i
  have hs : ContDiff ℝ ∞ (fun w : Variables (k+1) × Coefficients =>
      ((w.1.1,w.1.2 i),w.2)) :=
    (contDiff_fst.fst.prodMk ((contDiff_apply ℝ P i).comp contDiff_fst.snd)).prodMk contDiff_snd
  exact (vary_chart hf (c i)).comp hs

def changes (b : Coefficients) (c : Fin n → S) (z : Variables n) : Equations n :=
  fun i => drift b (c i) (z.1,z.2 i)

theorem changes_smooth (b : Coefficients) (c : Fin n → S) : ContDiff ℝ ∞ (changes b c) := by
  apply contDiff_pi.mpr
  intro i
  exact (drift_smooth b (c i)).comp
    (contDiff_fst.prodMk ((contDiff_apply ℝ P i).comp contDiff_snd))

theorem changes_deriv (b : Coefficients) (c : Fin n → S) (z v : Variables n) (i : Fin n) :
    fderiv ℝ (changes b c) z v i =
      fderiv ℝ (drift b (c i)) (z.1,z.2 i) (v.1,v.2 i) := by
  have hr := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk
    ((hasFDerivAt_apply i z.2).comp z hasFDerivAt_snd)
  have h₁ := ((drift_smooth b (c i)).differentiable (by simp)
    (z.1,z.2 i)).hasFDerivAt.comp z (f:=fun w => (w.1,w.2 i)) hr
  have h₂ := (hasFDerivAt_apply i (changes b c z)).comp z
    ((changes_smooth b c).differentiable (by simp) z).hasFDerivAt
  exact DFunLike.congr_fun (h₂.unique h₁) v

theorem lower_line (F : Movie) (c : Fin (k+1) → S) (z : Variables (k+1))
    (d b : Coefficients) (s : ℝ) :
    lower F c (z,d+s • b) = lower F c (z,d) + s • remove k (changes b c z) := by
  have he : rows (variation F (d+s • b)) c z =
      rows (variation F d) c z + s • changes b c z :=
    funext fun i => drift_line F (c i) d b (z.1,z.2 i) s
  simp only [lower,reduced,he,map_add,map_smul]

theorem lower_onto (hf : Smooth F) (hk : k ≤ 2) {c : Fin (k+1) → S} {z : Data (k+1)}
    (ht : z.1 ∈ OpenI) (hp : Injective (points c z)) (d : Coefficients) :
    Surjective (fderiv ℝ (lower F c) ((z.1,z.2.1),d)) := by
  apply line_onto (lower_smooth hf c)
  intro v
  obtain ⟨u,rfl⟩ := remove_onto k v
  obtain ⟨b,hb⟩ := choose_values (by omega) ht hp u
  have hh : changes b c (z.1,z.2.1) = u := funext hb
  exact ⟨b,fun s => by rw [lower_line,hh]⟩

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.upper_ae
#print axioms SphereQ.FullGP.lower_onto
