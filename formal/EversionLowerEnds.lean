import EversionLowerSquare

/-!
# Distinguishing heights at the two movie boundaries

There are only finitely many events at either end. For every two
preimages at an event, equality of their polynomial heights cuts out
a proper linear subspace of the full parameter space.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity.Variation
open Loops GP

abbrev μ : Measure Coefficients := Measure.addHaar

def marks (d : Coefficients) (x : S) := (d.2 (feature x.val)).1

def markEval (x : S) : Coefficients →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.apply ℝ Y (feature x.val)).comp
      (ContinuousLinearMap.snd ℝ Coeff Coeff))

theorem marks_ae {p : Fin 4 → S} (hp : Injective p) :
    ∀ᵐ d ∂μ, Injective (marks d ∘ p) := by
  suffices ∀ᵐ d ∂μ, ∀ i j : Fin 4, i ≠ j → marks d (p i) ≠ marks d (p j) by
    filter_upwards [this] with d h
    exact fun i j h' => Classical.byContradiction (fun hn => h i j hn h')
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : i = j
  · exact ae_of_all _ fun _ h => (h he).elim
  let L := (markEval (p i) - markEval (p j)).toLinearMap
  have hn : LinearMap.ker L ≠ ⊤ := by
    obtain ⟨B,hB⟩ := interpolation (by decide) hp
      (fun k => if k = i then ((1:ℝ),0,0) else 0)
    intro h
    have hh : ((0,B) : Coefficients) ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
    change (B (feature (p i).val)).1 - (B (feature (p j).val)).1 = 0 at hh
    simp [hB,Ne.symm he] at hh
  rw [ae_iff]
  apply measure_mono_null _ (μ.addHaar_submodule _ hn)
  intro d hd
  exact sub_eq_zero.mpr (not_not.mp (fun a => hd (fun _ => a)))

def Distinguishes (F : Movie) (d : Coefficients) : Prop :=
  ∀ t ∈ I, ∀ p y, Coincidence (F t) p y → Injective (marks d ∘ p)

theorem distinguishes_ae {F : Movie} (hf : Regular F) (ht : TransverseOn F 0 1) :
    ∀ᵐ d ∂μ, Distinguishes F d := by
  have : Finite (times F 0 1) := (ht.finite hf).to_subtype
  suffices ∀ᵐ d ∂μ, ∀ t : times F 0 1, ∀ p y, Coincidence (F t.val) p y →
      Injective (marks d ∘ p) by
    filter_upwards [this] with d h
    intro t hI p y hp
    exact h ⟨t,hI,fun hfree => hfree y p hp⟩ _ _ hp
  apply ae_all_iff.mpr
  intro t
  obtain ⟨y,p,A,ho⟩ := ht t.val t.property
  filter_upwards [marks_ae ho.distinct] with d h
  intro q z hq
  have he : z = y := Classical.byContradiction fun hn => ho.other z hn q hq.1 hq.2
  subst z
  intro i j hij
  obtain ⟨k,hk⟩ := ho.full _ (hq.2 i)
  obtain ⟨l,hl⟩ := ho.full _ (hq.2 j)
  change marks d (q i) = marks d (q j) at hij
  rw [hk,hl] at hij
  exact hq.1 (hk.trans ((congrArg p (h hij)).trans hl.symm))

theorem separated_ends {F G : Movie} {H : Sheet} {d : Coefficients} (hd : Deformation F G H)
    (hf : Distinguishes F d) (hg : Distinguishes G d)
    (z : E) (hz : z ∈ region) (he : z.1 = 0 ∨ z.1 = 1) (ht : z.2.1 ∈ I)
    (hr : residual H z = 0) : Injective (values (altitude d) z) := by
  obtain ⟨ha,hc⟩ := project hz hr
  have heq : values (altitude d) z = marks d ∘ nodes z := by
    funext i
    change (d.2 (feature (z.2.2.1 i))).1 = (d.2 (feature (unit (nodes z i)))).1
    rw [ha]
  rw [heq]
  rcases he with he|he
  · rw [he,hd.left] at hc
    exact hf _ ht _ _ hc
  · rw [he,hd.right] at hc
    exact hg _ ht _ _ hc

end SphereQ.Parity.Variation
end
#print axioms SphereQ.Parity.Variation.distinguishes_ae

