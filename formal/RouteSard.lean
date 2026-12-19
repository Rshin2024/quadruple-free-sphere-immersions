import RouteCore
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Avoidance of incidence conditions using relative perturbations -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

abbrev volume := (Measure.addHaar : Measure Param)

section General
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Enough for avoidance is the ability to prescribe the infinitesimal
change in each residual. Here the variation is exactly affine. -/
def Control (f : X × Param → Z) (x : X) :=
  ∀ v : Z, ∃ D : Param, ∀ B : Param, ∀ t : ℝ, f (x,B+t • D) = f (x,B) + t • v

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem Control.onto {f : X × Param → Z} {x : X}
    (h : Control f x) (hs : ContDiff ℝ ∞ f) (B : Param) :
    Surjective (fderiv ℝ f (x,B)) := by
  intro v
  obtain ⟨D,hD⟩ := h v
  refine ⟨(0,D),?_⟩
  have hd : HasDerivAt (fun t : ℝ => B + t • D) D 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const D).const_add B).congr_deriv (one_smul _ _)
  have h₁ := ((hs.differentiable (by simp) (x,B)).hasFDerivAt).comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk hd) (by simp)
  have h₂ : HasDerivAt (fun t : ℝ => f (x,B) + t • v) v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add _).congr_deriv (one_smul _ _)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall (hD B)))

theorem avoid {f : X × Param → Z} (hs : ContDiff ℝ ∞ f)
    (hd : Module.finrank ℝ X < Module.finrank ℝ Z) :
    ∀ᵐ B ∂volume, ∀ x : X, Control f x → f (x,B) ≠ 0 := by
  have hnull := exceptional_null hs hd.le
  have h : ∀ᵐ B ∂volume, B ∉ exceptional f := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [h] with B hB
  intro x hc hz
  apply hB
  refine ⟨(x,B),⟨hz,hc.onto hs B,?_⟩,rfl⟩
  intro hk
  exact hd.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (partialD f (x,B)).toLinearMap) hk)

end General

variable {F : Movie} {A : Curves} {m : Sites} {b t q : ℝ}

theorem adjust_add (m : Sites) (b t : ℝ) (B D : Param) (r : ℝ) (z : Arc) :
    adjust m b t (B+r • D) z = adjust m b t B z + r • adjust m b t D z := by
  unfold adjust
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_apply,smul_apply,smul_add,
    smul_comm r]
  abel

theorem curve_add (A : Curves) (m : Sites) (b t : ℝ) (B D : Param) (r : ℝ) (z : Arc) :
    val (curve A m b (B+r • D)) t z = val (curve A m b B) t z +
      r • (cutoff t • adjust m b t D z) := by
  rw [val,val,curve,curve,adjust_add,smul_add,smul_comm r]
  abel

theorem vary_add (F : Movie) (t : ℝ) (B D : Param) (r : ℝ) (x : S) :
    vary F (B+r • D).1 t x = vary F B.1 t x + r • (cutoff t • D.1 (feature x.val)) := by
  simp only [vary,Prod.fst_add,Prod.smul_fst,add_apply,
    smul_apply,smul_add,smul_comm r]
  abel

/-- Choose free arc values independently of all the adjustments on the
sphere. This works for several visits to distinct stations on one arc. -/
theorem prescribe_arcs {k : ℕ} (m : Sites) (hk : k ≤ 5)
    (ht : t ∈ Ioo (0:ℝ) 1) (B : Coeff) {z : Fin k → Arc}
    (hz : Injective z) (hfree : ∀ j, (z j).2 ∈ Ioo b 1) (w : Fin k → Y) :
    ∃ D : Param, D.1 = B ∧ ∀ i, cutoff t • adjust m b t D (z i) = w i := by
  let v (i : Fin k) := (freeWeight b (z i).2)⁻¹ •
    ((cutoff t)⁻¹ • w i - ramp b (z i).2 • B (feature (m (z i).1 t).val))
  obtain ⟨D,hD⟩ := interpolation hk (arcPoint_inj.comp hz) v
  refine ⟨(B,D,0,0),rfl,?_⟩
  intro i
  have hu : D (feature (arcPoint (z i)).val) = v i := hD i
  simp only [adjust,hu,v,smul_zero,add_zero,
    smul_inv_smul₀ (weight_pos (hfree i)).ne',add_sub_cancel,
    smul_inv_smul₀ (cutoff_pos ht).ne']

theorem prescribe_one (m : Sites) (ht : t ∈ Ioo (0:ℝ) 1) (i : J)
    (hq : q ∈ Ioo b 1) (v : Y) :
    ∃ D : Param, D.1 = 0 ∧ cutoff t • adjust m b t D (i,q) = v := by
  obtain ⟨D,h0,h⟩ := prescribe_arcs (k:=1) (z:=fun _ => (i,q)) m (by decide) ht 0
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hq) (fun _ => v)
  exact ⟨D,h0,h 0⟩

end SphereQ.Route
end
#print axioms SphereQ.Route.avoid
#print axioms SphereQ.Route.prescribe_arcs
