import AccessJet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Regular-value tools for static surfaces and access paths

The square and overdetermined cases follow from the parametric result
for nonpositive expected dimension. An affine parameter variation gives
a particularly simple proof of full derivative rank.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

section Sard
variable {X D Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : X × D → Z}

theorem affine_onto (hs : ContDiff ℝ ∞ G) {x : X} {B : D}
    (h : ∀ v : Z, ∃ A : D, ∀ r : ℝ, G (x,B+r • A) = G (x,B) + r • v) :
    Surjective (fderiv ℝ G (x,B)) := by
  intro v
  obtain ⟨A,hA⟩ := h v
  have line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u w : E) :
      HasDerivAt (fun r : ℝ => u+r • w) w 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add u).congr_deriv (one_smul _ _)
  have hd := (hs.differentiable (by simp) (x,B)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) x).prodMk (line B A)) (by simp)
  exact ⟨(0,A),hd.unique ((line (G (x,B)) v).congr_of_eventuallyEq (Eventually.of_forall hA))⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z]
  [MeasurableSpace D] [BorelSpace D]

theorem regular_values (hs : ContDiff ℝ ∞ G)
    (hd : Module.finrank ℝ X = Module.finrank ℝ Z) :
    ∀ᵐ B ∂(Measure.addHaar : Measure D), ∀ x, G (x,B) = 0 →
      Surjective (fderiv ℝ G (x,B)) → Injective (fderiv ℝ (fun u => G (u,B)) x) := by
  have h : ∀ᵐ B ∂(Measure.addHaar : Measure D), B ∉ exceptional G := by
    rw [ae_iff]
    simpa using exceptional_null hs hd.le
  filter_upwards [h] with B hB
  intro x hx hi
  rw [← partialD_eq hs]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (partialD G (x,B)).toLinearMap)).mpr
  exact Classical.byContradiction fun hn => hB ⟨(x,B),⟨hx,hi,hn⟩,rfl⟩

theorem no_values (hs : ContDiff ℝ ∞ G)
    (hd : Module.finrank ℝ X < Module.finrank ℝ Z) :
    ∀ᵐ B ∂(Measure.addHaar : Measure D), ∀ x, Surjective (fderiv ℝ G (x,B)) →
      G (x,B) ≠ 0 := by
  have h : ∀ᵐ B ∂(Measure.addHaar : Measure D), B ∉ exceptional G := by
    rw [ae_iff]
    simpa using exceptional_null hs hd.le
  filter_upwards [h] with B hB
  intro x hi hx
  apply hB
  refine ⟨(x,B),⟨hx,hi,?_⟩,rfl⟩
  exact fun hn => hd.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (partialD G (x,B)).toLinearMap) hn)

theorem small_choice {P Q : D → Prop} (hp : ∀ᵐ B ∂(Measure.addHaar : Measure D), P B)
    (hq : ∀ᶠ B in 𝓝 (0 : D), Q B) : ∃ B, P B ∧ Q B := by
  obtain ⟨V,hV,ho,h₀⟩ := _root_.mem_nhds_iff.mp hq
  have hn : ¬ V ⊆ {B | ¬P B} := fun h =>
    ho.measure_ne_zero _ ⟨0,h₀⟩ (measure_mono_null h (ae_iff.mp hp))
  obtain ⟨B,hb,hp'⟩ := not_subset.mp hn
  exact ⟨B,not_not.mp hp',hV hb⟩

end Sard

abbrev Form := Y →L[ℝ] ℝ
abbrev PlaneForm := P →L[ℝ] ℝ

theorem dual_dim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq,
    Module.finrank_linearMap ℝ ℝ, Module.finrank_self, mul_one]

def adjust (f : Map) (B : Coeff) : Map := fun x => f x + B (feature x.val)

variable {f : Map} {c : S} {p : P}

theorem adjust_smooth (hf : Imm f) (B : Coeff) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ (adjust f B) :=
  hf.1.add (B.contDiff.contMDiff.comp feature_sphere)

theorem smooth_patch (hf : Imm f) (c : S) : ContDiff ℝ ∞ (f ∘ param c) :=
  (hf.1.comp (param_smooth c)).contDiff

theorem adjust_value (f : Map) (B D : Coeff) (r : ℝ) (c : S) (p : P) :
    adjust f (B+r • D) (param c p) = adjust f B (param c p) + r • D (values c p) := by
  simp only [adjust,add_apply,smul_apply,values,comp_apply,raw,add_assoc]

def derivAt (f : Map) (c : S) (p : P) := fderiv ℝ (f ∘ param c) p

theorem adjust_deriv (hf : Imm f) (B : Coeff) (c : S) (p : P) :
    derivAt (adjust f B) c p = derivAt f c p + jet B c p :=
  (((smooth_patch hf c).differentiable (by simp) p).hasFDerivAt.add
    (B.hasFDerivAt.comp p ((feature_patch c).differentiable (by simp) p).hasFDerivAt)).fderiv

theorem adjust_jet (hf : Imm f) (B D : Coeff) (r : ℝ) (c : S) (p : P) :
    derivAt (adjust f (B+r • D)) c p = derivAt (adjust f B) c p + r • jet D c p := by
  rw [adjust_deriv hf,adjust_deriv hf,jet,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp,← add_assoc]
  rfl

theorem adjust_joint (hf : Imm f) (c : S) :
    ContDiff ℝ ∞ (fun z : Coeff × P => adjust f z.1 (param c z.2)) :=
  ((smooth_patch hf c).comp contDiff_snd).add
    (contDiff_fst.clm_apply ((feature_patch c).comp contDiff_snd))

theorem adjust_jet_joint (hf : Imm f) (c : S) :
    ContDiff ℝ ∞ (fun z : Coeff × P => derivAt (adjust f z.1) c z.2) := by
  have hd : ContDiff ℝ ∞ (derivAt f c) := (smooth_patch hf c).fderiv_right le_rfl
  have hj : ContDiff ℝ ∞ (fderiv ℝ (values c)) := (feature_patch c).fderiv_right le_rfl
  simp_rw [adjust_deriv hf]
  exact (hd.comp contDiff_snd).add (contDiff_fst.clm_comp (hj.comp contDiff_snd))

end SphereQ.Access
end
#print axioms SphereQ.Access.regular_values
