import EversionTraceMultiplier

/-! # Fixed geometric constraints and independently variable coordinates -/
noncomputable section
open Set Function Filter Module MeasureTheory
open scoped Topology ContDiff
namespace SphereQ.Trace
open Boundary GP

variable {X D Z C : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  {F : X × D → Z} {f : X → C} {x : X} {d : D} {U : Set X}

def system (f : X → C) (F : X × D → Z) (w : X × D) : C × Z := (f w.1,F w)

def Values (F : X × D → Z) (x : X) (d : D) : Prop :=
  ∀ z : Z, ∃ b : D, ∀ t : ℝ, F (x,d+t • b) = F (x,d) + t • z

def Jets (F : X × D → Z) (x : X) (d : D) : Prop :=
  ∀ T : X →L[ℝ] Z, ∃ (b : D) (B : X → Z), B x = 0 ∧ HasFDerivAt B T x ∧
    ∀ y (t : ℝ), F (y,d+t • b) = F (y,d) + t • B y

theorem system_smooth (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ F (x,d)) :
    ContDiffAt ℝ ∞ (system f F) (x,d) :=
  (hf.comp (x,d) (f:=Prod.fst) contDiffAt_fst).prodMk hs

theorem system_onto (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ F (x,d))
    (hr : Surjective (fderiv ℝ f x)) (hv : Values F x d) :
    Surjective (fderiv ℝ (system f F) (x,d)) := by
  let A := fderiv ℝ (system f F) (x,d)
  have h := ((system_smooth hf hs).differentiableAt (by simp)).hasFDerivAt
  rintro ⟨c,z⟩
  obtain ⟨u,hu⟩ := hr c
  have hc : (A (u,0)).1 = c := by
    have hh := h.fst.comp_hasDerivAt_of_eq 0
      ((line_deriv x u).prodMk (hasDerivAt_const (0:ℝ) d)) (by simp)
    have ht := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv x u) (by simp)
    exact (hh.unique ht).trans hu
  obtain ⟨b,hb⟩ := hv (z-(A (u,0)).2)
  have hz : A (0,b) = (0,z-(A (u,0)).2) := by
    have hh := h.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0:ℝ) x).prodMk (line_deriv d b)) (by simp)
    exact hh.unique (((hasDerivAt_const (0:ℝ) (f x)).prodMk
      (line_deriv (F (x,d)) (z-(A (u,0)).2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => Prod.ext rfl (hb t)))
  refine ⟨(u,0)+(0,b),?_⟩
  change A _ = _
  rw [map_add,hz]
  exact Prod.ext ((add_zero _).trans hc) (add_sub_cancel _ _)

theorem system_controlled (hf : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ F (x,d))
    (hr : Surjective (fderiv ℝ f x)) (hv : Values F x d) (hj : Jets F x d) :
    Controlled (system f F) x d := by
  refine ⟨system_onto hf hs hr hv,?_⟩
  intro l hn hl k
  have hne : ∃ z : Z, l (0,z) ≠ 0 := by
    by_contra! hz
    apply hn
    apply ContinuousLinearMap.ext
    rintro ⟨c,z⟩
    obtain ⟨u,hu⟩ := hr c
    let A := partialD (system f F) (x,d)
    have ha : (A u).1 = c := by
      have hh := ((system_smooth hf hs).differentiableAt (by simp)).hasFDerivAt.fst
        |>.comp_hasDerivAt_of_eq 0 ((line_deriv x u).prodMk (hasDerivAt_const (0:ℝ) d)) (by simp)
      have ht := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 (line_deriv x u) (by simp)
      exact (hh.unique ht).trans hu
    have he : (c,z) = A u + (0,z-(A u).2) := Prod.ext
      ((add_zero _).trans ha).symm (add_sub_cancel _ _).symm
    have hh : l (A u) = 0 := DFunLike.congr_fun hl u
    rw [he,map_add,hh,hz,add_zero]
    rfl
  obtain ⟨z,hz⟩ := hne
  let v := (l (0,z))⁻¹ • z
  have h₀ : l (0,v) = 1 := by
    have he : ((0:C),v) = (l (0,z))⁻¹ • ((0:C),z) := Prod.ext (smul_zero _).symm rfl
    rw [he,map_smul,smul_eq_mul,inv_mul_cancel₀ hz]
  obtain ⟨b,B,hB,hB',he⟩ := hj (k.smulRight v)
  let Q := fun y => ((0:C),B y)
  have hQ := (hasFDerivAt_const (𝕜:=ℝ) (0:C) x).prodMk hB'
  refine ⟨b,Q,Prod.ext rfl hB,hQ.differentiableAt,?_,?_⟩
  · rw [show fderiv ℝ Q x = _ from hQ.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    change l (0,k y • v) = k y
    have ht : ((0:C),k y • v) = k y • ((0:C),v) := Prod.ext (smul_zero _).symm rfl
    rw [ht,map_smul,h₀,smul_eq_mul,mul_one]
  · intro y t
    exact Prod.ext (by simp [system,Q]) (he y t)

end SphereQ.Trace
end
#print axioms SphereQ.Trace.system_controlled
