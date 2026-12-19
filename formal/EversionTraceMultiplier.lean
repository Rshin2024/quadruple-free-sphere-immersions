import EversionLowerDegree

/-!
# Parametric regularity with first derivative control

At a singular zero a nonzero covector annihilates the derivative in
the unknowns. The incidence and the paired derivative form a square
system after adjoining this covector as an unknown. Scaling it gives a
kernel direction. Thus the system has no such zero for almost every
parameter, provided parameter directions control the paired first
derivative while preserving the value.
-/
noncomputable section
open Set Function Filter Module MeasureTheory
open scoped Topology ContDiff
namespace SphereQ.Trace
open Boundary GP

abbrev Dual (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

variable {X D Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : X × D → Z} {x : X} {d : D} {l : Dual Z} {U : Set X}

def augmented (F : X × D → Z) (w : (X × Dual Z) × D) : Z × Dual X :=
  (F (w.1.1,w.2),w.1.2.comp (partialD F (w.1.1,w.2)))

def Controlled (F : X × D → Z) (x : X) (d : D) : Prop :=
  Surjective (fderiv ℝ F (x,d)) ∧
  ∀ l : Dual Z, l ≠ 0 → l.comp (partialD F (x,d)) = 0 → ∀ k : Dual X,
    ∃ (b : D) (B : X → Z), B x = 0 ∧ DifferentiableAt ℝ B x ∧
      l.comp (fderiv ℝ B x) = k ∧
      ∀ y (t : ℝ), F (y,d+t • b) = F (y,d) + t • B y

theorem partial_at (hs : ContDiffAt ℝ ∞ F (x,d)) :
    partialD F (x,d) = fderiv ℝ (fun y => F (y,d)) x := by
  have h : HasFDerivAt (fun y => (y,d)) (ContinuousLinearMap.inl ℝ X D) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const d x)
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp x h).fderiv.symm

theorem partial_smooth (hs : ContDiffAt ℝ ∞ F (x,d)) :
    ContDiffAt ℝ ∞ (partialD F) (x,d) :=
  (hs.fderiv_right le_rfl).clm_comp contDiffAt_const

theorem augmented_smooth (hs : ContDiffAt ℝ ∞ F (x,d)) (l : Dual Z) :
    ContDiffAt ℝ ∞ (augmented F) ((x,l),d) := by
  let p := fun w : (X × Dual Z) × D => (w.1.1,w.2)
  have hp : ContDiffAt ℝ ∞ p ((x,l),d) := contDiffAt_fst.fst.prodMk contDiffAt_snd
  exact (hs.comp ((x,l),d) (f:=p) hp).prodMk (contDiffAt_fst.snd.clm_comp ((partial_smooth hs).comp ((x,l),d) (f:=p) hp))

theorem augmented_kernel (hs : ContDiffAt ℝ ∞ F (x,d))
    (hl : l.comp (partialD F (x,d)) = 0) :
    fderiv ℝ (fun w => augmented F (w,d)) (x,l) (0,l) = 0 := by
  let G := fun w => augmented F (w,d)
  have hd : DifferentiableAt ℝ G (x,l) :=
    ((augmented_smooth hs l).comp (x,l) (f := fun u => (u,d))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have he (t : ℝ) : G (x,l+t • l) = G (x,l) := by
    simp only [G,augmented,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,
      hl,smul_zero,add_zero]
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) x).prodMk (line_deriv l l)) (by simp)
  exact hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall he))

theorem paired_adjustment (hs : ∀ d, ContDiffAt ℝ ∞ F (x,d))
    (hc : Controlled F x d) (hn : l ≠ 0) (hl : l.comp (partialD F (x,d)) = 0)
    (k : Dual X) :
    ∃ b : D, fderiv ℝ (augmented F) ((x,l),d) (0,b) = (0,k) := by
  obtain ⟨b,B,hz,hb,hk,h⟩ := hc.2 l hn hl k
  have hd : DifferentiableAt ℝ (fun y => F (y,d)) x :=
    ((hs d).comp x (f:=fun y => (y,d)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hp (t : ℝ) : partialD F (x,d+t • b) = partialD F (x,d) + t • fderiv ℝ B x := by
    rw [partial_at (hs _),partial_at (hs _),show (fun y => F (y,d+t • b)) =
      (fun y => F (y,d) + t • B y) from funext fun y => h y t]
    exact (hd.hasFDerivAt.add (hb.hasFDerivAt.const_smul t)).fderiv
  have he (t : ℝ) : augmented F ((x,l),d+t • b) = augmented F ((x,l),d) + t • (0,k) := by
    simp only [augmented,h,hz,smul_zero,add_zero,hp,ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul,hk,Prod.smul_mk,Prod.mk_add_mk]
  have hh := ((augmented_smooth (hs d) l).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) (x,l)).prodMk (line_deriv d b)) (by simp)
  exact ⟨b,hh.unique ((line_deriv _ ((0:Z),k)).congr_of_eventuallyEq
    (Eventually.of_forall he))⟩

theorem augmented_onto (hs : ∀ d, ContDiffAt ℝ ∞ F (x,d))
    (hc : Controlled F x d) (hn : l ≠ 0) (hl : l.comp (partialD F (x,d)) = 0) :
    Surjective (fderiv ℝ (augmented F) ((x,l),d)) := by
  let A := fderiv ℝ (augmented F) ((x,l),d)
  rintro ⟨z,k⟩
  obtain ⟨u,hu⟩ := hc.1 z
  let v := ((u.1,(0 : Dual Z)),u.2)
  have hv : (A v).1 = z := by
    have hh := ((augmented_smooth (hs d) l).differentiableAt (by simp)).hasFDerivAt.fst
      |>.comp_hasDerivAt_of_eq 0 (line_deriv ((x,l),d) v) (by simp)
    have ht := ((hs d).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv (x,d) u) (by simp)
    exact (hh.unique ht).trans hu
  obtain ⟨b,hb⟩ := paired_adjustment hs hc hn hl (k-(A v).2)
  refine ⟨v+(0,b),?_⟩
  rw [map_add,hb]
  exact Prod.ext ((add_zero _).trans hv) (add_sub_cancel _ _)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z]
  [MeasurableSpace D] [BorelSpace D]

theorem controlled_ae (ho : IsOpen U) (hs : ∀ x ∈ U, ∀ d, ContDiffAt ℝ ∞ F (x,d)) :
    ∀ᵐ d ∂(Measure.addHaar : Measure D), ∀ x ∈ U, F (x,d) = 0 → Controlled F x d →
      Surjective (fderiv ℝ (fun y => F (y,d)) x) := by
  let W := {w : (X × Dual Z) × D | w.1.1 ∈ U}
  have hw : IsOpen W := ho.preimage continuous_fst.fst
  have hd : finrank ℝ (X × Dual Z) = finrank ℝ (Z × Dual X) := by
    rw [finrank_prod,finrank_prod,dual_dim,dual_dim,add_comm]
  have hh : ContDiffOn ℝ ∞ (augmented F) W := by
    rintro ⟨⟨x,l⟩,d⟩ hx
    exact (augmented_smooth (hs x hx d) l).contDiffWithinAt
  filter_upwards [regular_ae hw hh hd.le] with d h
  intro x hx hz hc
  rw [← partial_at (hs x hx d)]
  by_contra hn
  obtain ⟨l,hl,he⟩ := annihilator hn
  have hreg := h (x,l) hx (Prod.ext hz he) (augmented_onto (hs x hx) hc hl he)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℝ (fun y => augmented F (y,d)) (x,l)).toLinearMap)).mpr hreg
  have hzero : ((0 : X),l) = 0 :=
    hi ((augmented_kernel (hs x hx d) he).trans (map_zero _).symm)
  exact hl (congrArg Prod.snd hzero)

end SphereQ.Trace
end
#print axioms SphereQ.Trace.controlled_ae
