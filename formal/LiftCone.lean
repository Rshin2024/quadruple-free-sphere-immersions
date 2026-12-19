import LiftHemisphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Omitted line for a smooth sphere in four-space

In either stereographic chart, the cone of all real multiples has three
parameters. We add a dummy fourth coordinate so the singular-Jacobian
theorem applies to a map from four-space to itself. A common omitted
vector can then be chosen for two such cones.
-/

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff Manifold
namespace SphereQ.Lifting

def forgetLast : W →L[ℝ] ℝ × P :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x 0, WithLp.toLp 2 ![x 1,x 2])
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i <;> rfl
    map_smul' := by
      intro c x
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i <;> rfl }

theorem forget_surjective : Surjective forgetLast := by
  rintro ⟨s,p⟩
  refine ⟨WithLp.toLp 2 ![s,p 0,p 1,0],Prod.ext rfl ?_⟩
  ext i
  fin_cases i <;> rfl

theorem forget_not_injective : ¬Injective forgetLast := by
  let v : W := EuclideanSpace.single 3 1
  have hv : forgetLast v = 0 := by
    change (v 0,(WithLp.toLp 2 ![v 1,v 2] : P)) = ((0 : ℝ),(0 : P))
    apply Prod.ext
    · simp [v]
    · ext i
      fin_cases i <;> simp [v]
  intro hinj
  have hz := hinj (hv.trans (map_zero _).symm)
  have hn : ‖v‖ = 1 := by simp [v]
  rw [hz,norm_zero] at hn
  exact zero_ne_one hn

/-- Smooth images of three-dimensional parameter domains in W have
zero four-dimensional measure. -/
theorem range_null {g : ℝ × P → W} (hg : Differentiable ℝ g) :
    (Measure.addHaar : Measure W) (range g) = 0 := by
  let F := g ∘ forgetLast
  let D := fun x => (fderiv ℝ g (forgetLast x)).comp forgetLast
  have hD (x : W) : HasFDerivAt F (D x) x :=
    (hg (forgetLast x)).hasFDerivAt.comp x forgetLast.hasFDerivAt
  have hzero (x : W) : (D x).det = 0 := by
    by_contra hn
    have hu := ((D x).toLinearMap.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hn)
    have hi : Injective (D x) :=
      LinearMap.ker_eq_bot.mp (((D x).toLinearMap.isUnit_iff_ker_eq_bot).mp hu)
    exact forget_not_injective (fun u v he => hi (congrArg (fderiv ℝ g (forgetLast x)) he))
  have hr : F '' univ = range g := by
    unfold F
    rw [image_univ,range_comp,range_eq_univ.mpr forget_surjective,image_univ]
  rw [← hr]
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
    (fun x _ => (hD x).hasFDerivWithinAt) (fun x _ => hzero x)

def cone (q : S → W) : Set W := {v | ∃ x : S, ∃ s : ℝ, v = s • q x}

theorem cone_null {q : S → W} (hs : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q) :
    (Measure.addHaar : Measure W) (cone q) = 0 := by
  let g := fun (c : S) (z : ℝ × P) => z.1 • q (param c z.2)
  have hg (c : S) : Differentiable ℝ (g c) := by
    have hc : ContDiff ℝ ∞ (q ∘ param c) := (hs.comp (param_smooth c)).contDiff
    exact (contDiff_fst.smul (hc.comp contDiff_snd)).differentiable (by simp)
  have hsub : cone q ⊆ range (g pole) ∪ range (g (-pole)) := by
    rintro _ ⟨x,s,rfl⟩
    have mem (c : S) (hx : x ∈ (chartAt P c).source) : s • q x ∈ range (g c) := by
      refine ⟨(s,chartAt P c x),?_⟩
      change s • q ((chartAt P c).symm (chartAt P c x)) = _
      rw [(chartAt P c).left_inv hx]
    have hx : x ∈ north ∪ south := by rw [cover]; exact mem_univ _
    rcases hx with hn|hs'
    · exact .inl (mem _ (north_subset hn))
    · exact .inr (mem _ (south_subset hs'))
  exact measure_mono_null hsub (measure_union_null (range_null (hg _)) (range_null (hg _)))

theorem common_omission {q r : S → W}
    (hq : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q) (hr : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ r) :
    ∃ v : W, (∀ x : S, ∀ t : ℝ, v ≠ t • q x) ∧ (∀ x : S, ∀ t : ℝ, v ≠ t • r x) := by
  have hn : cone q ∪ cone r ≠ univ := by
    intro he
    have h := measure_union_null (cone_null hq) (cone_null hr)
    rw [he] at h
    exact isOpen_univ.measure_ne_zero _ univ_nonempty h
  obtain ⟨v,hv⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hn)
  exact ⟨v,fun x t h => hv (.inl ⟨x,t,h⟩),fun x t h => hv (.inr ⟨x,t,h⟩)⟩

end SphereQ.Lifting
end
#print axioms SphereQ.Lifting.common_omission
