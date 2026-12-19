import FullGPFamily

/-!
# Relative general position for ordered pairs and triples

The paired derivative equations are controlled inductively. For a
nonzero annihilator each component is nonzero, since deleting a
sheet leaves a system already known to be regular. Independent first
jets then prescribe the whole paired derivative by varying the
coefficients without changing the values.
-/
noncomputable section
open Set Function Filter Module MeasureTheory ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation)

variable {F : Movie} {k : ℕ}

def split (i : Fin (k+1)) : Patch →L[ℝ] Variables (k+1) :=
  (if i = 0 then ContinuousLinearMap.fst ℝ ℝ P else 0).prod
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (k+1) => P) i).comp
      (ContinuousLinearMap.snd ℝ ℝ P))

theorem split_sum (v : Variables (k+1)) :
    ∑ i, split i (v.1,v.2 i) = v := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    have he (i : Fin (k+1)) :
        (split i (v.1,v.2 i)).1 = if i = 0 then v.1 else 0 := by
      unfold split
      split <;> rfl
    simp [he]
  · rw [Prod.snd_sum]
    exact Finset.univ_sum_single v.2

theorem contract (l : Equations k →L[ℝ] ℝ) {w : Equations (k+1)}
    (hw : ∀ i, l (remove k (Pi.single i (w i))) = 1) (r : Fin (k+1) → ℝ) :
    l (remove k (fun i => r i • w i)) = ∑ i, r i := by
  let a : Equations (k+1) := fun i => r i • w i
  have he : a = ∑ i, r i • (Pi.single i (w i) : Equations (k+1)) := by
    simp_rw [← Pi.single_smul]
    exact (Finset.univ_sum_single a).symm
  change l (remove k a) = _
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hw,smul_eq_mul,mul_one]

theorem prescribe_paired (hk : 1 ≤ k) (hk' : k ≤ 2)
    {c : Fin (k+1) → S} {z : Variables (k+1)} (ht : z.1 ∈ OpenI)
    (hp : Injective (fun i => param (c i) (z.2 i)))
    {l : Equations k →L[ℝ] ℝ} {w : Equations (k+1)}
    (hw : ∀ i, l (remove k (Pi.single i (w i))) = 1)
    (a : Variables (k+1) →L[ℝ] ℝ) :
    ∃ b : Coefficients, changes b c z = 0 ∧
      l.comp ((remove k).comp (fderiv ℝ (changes b c) z)) = a := by
  let T := fun i => (a.comp (split i)).smulRight (w i)
  obtain ⟨b,hb,hJ⟩ := first_jets hk hk' hp ht T
  refine ⟨b,funext hb,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  let r := fun i => a (split i (v.1,v.2 i))
  have he : fderiv ℝ (changes b c) z v = (fun i => r i • w i) := by
    funext i
    rw [changes_deriv,hJ]
    rfl
  change l (remove k (fderiv ℝ (changes b c) z v)) = a v
  rw [he,contract l hw]
  unfold r
  rw [← map_sum,split_sum]

theorem lower_controlled (hf : Smooth F) (hk : 1 ≤ k) (hk' : k ≤ 2)
    {d : Coefficients} (hr : RegularSystems (variation F d) k)
    {b : Fin (k+1) → Bool} {z : Data (k+1)} (ht : z.1 ∈ OpenI)
    (hp : Injective (points (origin ∘ b) z))
    (he : system (variation F d) (origin ∘ b) z = 0) :
    Trace.Controlled (lower F (origin ∘ b)) (z.1,z.2.1) d := by
  let c := origin ∘ b
  let x := (z.1,z.2.1)
  have hv := Trace.variation_smooth hf d
  refine ⟨lower_onto hf hk' ht hp d,?_⟩
  intro l hn hl a
  rw [partialD_eq (lower_smooth hf c)] at hl
  change l.comp (fderiv ℝ (reduced (variation F d) c) x) = 0 at hl
  rw [reduced_deriv hv] at hl
  choose w hw using all_components (deletion hv hr ht hp he) hn hl
  obtain ⟨B,hB,h₁⟩ := prescribe_paired hk hk' (c:=c) (z:=x) ht hp hw a
  let G := remove k ∘ changes B c
  have hd := (remove k).hasFDerivAt.comp x
    ((changes_smooth B c).differentiable (by simp) x).hasFDerivAt
  refine ⟨B,G,(congrArg (remove k) hB).trans (map_zero _),hd.differentiableAt,?_,
    fun y s => lower_line F c y d B s⟩
  rw [show fderiv ℝ G x = _ from hd.fderiv]
  exact h₁

theorem next_ae (hf : Smooth F) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (h : ∀ᵐ d ∂μ, RegularSystems (variation F d) k) :
    ∀ᵐ d ∂μ, RegularSystems (variation F d) (k+1) := by
  unfold RegularSystems
  apply ae_all_iff.mpr
  intro b
  let c := origin ∘ b
  have hs := Trace.controlled_ae (F:=lower F c) isOpen_univ
    (fun _ _ _ => (lower_smooth hf c).contDiffAt)
  filter_upwards [h,hs] with d hd hr
  intro z ht hp he
  apply recover_rank (Trace.variation_smooth hf d)
  exact hr (z.1,z.2.1) (mem_univ _) (reduced_zero he)
    (lower_controlled hf hk hk' hd ht hp he)

theorem pair_ae (hf : Smooth F) : ∀ᵐ d ∂μ, RegularSystems (variation F d) 2 :=
  next_ae (k:=1) hf le_rfl (by decide)
    (ae_of_all _ fun d => one_system (Trace.variation_smooth hf d))

theorem triple_ae (hf : Smooth F) : ∀ᵐ d ∂μ, RegularSystems (variation F d) 3 :=
  next_ae (k:=2) hf (by decide) le_rfl (pair_ae hf)

theorem simultaneous (hf : Smooth F) :
    ∀ᵐ d ∂μ, RegularSystems (variation F d) 2 ∧ RegularSystems (variation F d) 3 ∧
      RegularSystems (variation F d) 4 ∧ RegularSystems (variation F d) 5 :=
  (pair_ae hf).and ((triple_ae hf).and
    ((upper_ae hf le_rfl (by decide)).and (upper_ae hf (by decide) le_rfl)))

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.simultaneous
