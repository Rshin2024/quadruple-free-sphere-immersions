import Radial
import SphereEversionBridge

/-!
# From a deformation of tangent monomorphisms to an actual regular homotopy

We use the parametric h-principle for the immersion relation proved by
the SphereEversion project. The formal section is built from the actual
derivative field of an arbitrary immersion, with the endpoints retained.
This step concerns unrestricted homotopies.
-/

noncomputable section
open Set Filter Function Metric
open scoped Manifold ContDiff RealInnerProductSpace Topology
namespace SphereQ

abbrev identField : S → Mat := fun _ => ContinuousLinearMap.id ℝ V
variable {A B C : S → Mat}

theorem FieldPath.trans (h₀ : FieldPath A B) (h₁ : FieldPath B C) : FieldPath A C := by
  obtain ⟨H,hH,hI,h0,h1⟩ := h₀
  obtain ⟨J,hJ,hK,j0,j1⟩ := h₁
  let F := fun t : ℝ => if t ≤ 1/2 then H (smoothStep (2*t)) else J (smoothStep (2*t-1))
  have hleft (t : ℝ) (ht : t < 5/8) : F t = H (smoothStep (2*t)) := by
    unfold F
    split
    · rfl
    · rw [smoothStep.of_lt (by linarith : 2*t-1 < 1/4),
        smoothStep.of_gt (by linarith : 3/4 < 2*t),j0,h1]
  have sm (G : ℝ → S → Mat) (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry G))
      {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry (fun t => G (smoothStep (f t)))) :=
    ContMDiff.comp (f:=fun z : ℝ × S => (smoothStep (f z.1),z.2)) hs
      (((smoothStep.smooth.comp hf).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨F,?_,?_,?_,?_⟩
  · rintro ⟨t,x⟩
    rcases lt_or_ge t (5/8) with ht|ht
    · have hs := sm H hH (f:=fun t => 2*t) (contDiff_const.mul contDiff_id)
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (gt_mem_nhds ht)] with z hz
      exact congrFun (hleft z.1 hz) z.2
    · have hs := sm J hJ (f:=fun t => 2*t-1)
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (lt_mem_nhds (by linarith : 1/2 < t))] with z hz
      exact congrFun (if_neg (not_le.mpr hz) :
        F z.1 = J (smoothStep (2*z.1-1))) z.2
  · intro t
    unfold F
    split
    · exact hI _
    · exact hK _
  · rw [hleft 0 (by norm_num),mul_zero,smoothStep.zero,h0]
  · norm_num [F,smoothStep.one,j1]

theorem unit_deriv_injective (x : S) :
    Injective (mvfderiv (𝓡 2) unit x) := injective_mvfderiv_subtypeVal_sphere x

theorem unit_tangent (x : S) (v : TangentSpace (𝓡 2) x) :
    ⟪mvfderiv (𝓡 2) unit x v, unit x⟫ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mp
  rw [← range_mvfderiv_subtypeVal (n:=2) x]
  exact LinearMap.mem_range_self ..

theorem inject_on_tangent (hi : BundleMono A) (x : S) :
    Injective ((A x).comp (mvfderiv (𝓡 2) unit x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  exact unit_deriv_injective x ((hi x _ (unit_tangent x v) hv).trans (map_zero _).symm)

abbrev ImmRel := immersionRel (𝓡 2) S 𝓘(ℝ,V) V

variable {g : S → V}

def linearBase (g : S → V) (z : ℝ × S) : V := (1-z.1) • g z.2 + z.1 • unit z.2

theorem linearBase_smooth (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g) :
    ContMDiff Scene 𝓘(ℝ,V) ∞ (linearBase g) := by
  have hf : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ S) := contMDiff_fst
  exact (((contMDiff_const (c:=(1:ℝ))).sub hf).smul (hg.comp contMDiff_snd)).add
    (hf.smul (unit_smooth.comp contMDiff_snd))

def formalArc (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
    {H : ℝ → S → Mat} (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry H))
    (hi : ∀ t, BundleMono (H t)) : HtpyFormalSol ImmRel :=
  { familyJoin (linearBase_smooth hg)
      (familyTwist (drop (oneJetExtSec ⟨unit,unit_smooth⟩)) (uncurry H) hs) with
    is_sol' := fun t x => inject_on_tangent (hi t) x }

def clocked (q : HtpyFormalSol ImmRel) : HtpyFormalSol ImmRel :=
  q.reindex ⟨smoothStep, smoothStep.smooth.contMDiff⟩

theorem arc_holonomic (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
    {H : ℝ → S → Mat} (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry H))
    (hi : ∀ t, BundleMono (H t)) (h0 : H 0 = radialD g) (h1 : H 1 = identField) :
    ∀ᶠ z : ℝ × S in 𝓝ˢ (({0,1} : Set ℝ) ×ˢ univ),
      (clocked (formalArc hg hs hi) z.1).toOneJetSec.IsHolonomicAt z.2 := by
  let U := Iio (1/4 : ℝ) ∪ Ioi (3/4)
  have hm : (U ×ˢ (univ : Set S)) ∈ 𝓝ˢ (({0,1} : Set ℝ) ×ˢ univ) := by
    apply ((isOpen_Iio.union isOpen_Ioi).prod isOpen_univ).mem_nhdsSet.mpr
    rintro ⟨t,x⟩ ⟨ht,_⟩
    refine ⟨?_,mem_univ _⟩
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact Or.inl (by norm_num : (0:ℝ) < 1/4)
    · exact Or.inr (by norm_num : 3/4 < (1:ℝ))
  filter_upwards [hm] with z hz
  change mvfderiv (𝓡 2) (fun x => linearBase g (smoothStep z.1,x)) z.2 =
    (H (smoothStep z.1) z.2).comp (mvfderiv (𝓡 2) unit z.2)
  rcases hz.1 with h|h
  · rw [smoothStep.of_lt h,h0]
    simp only [linearBase,sub_zero,one_smul,zero_smul,add_zero]
    exact (radialD_tangent hg z.2).symm
  · rw [smoothStep.of_gt h,h1]
    simp only [linearBase,sub_self,zero_smul,zero_add,one_smul]
    rfl

/-- The only datum here beyond a smooth map is a path of fields of
linear maps, injective on the tangent planes and having the prescribed
endpoints. The h-principle gives an unrestricted path of immersions. -/
theorem regular_from_field (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
    (h : FieldPath (radialD g) identField) :
    ∃ F : Movie, Regular F ∧ F 0 = coordinates ∘ g ∧ F 1 = outward := by
  obtain ⟨H,hs,hi,h0,h1⟩ := h
  have hdim : Module.finrank ℝ P < Module.finrank ℝ V := by simp [P,V]
  have hC : IsClosed (({0,1} : Set ℝ) ×ˢ (univ : Set S)) :=
    (Set.Finite.isClosed (by simp : ({0,1} : Set ℝ).Finite)).prod isClosed_univ
  have ha := immersionRel_satisfiesHPrincipleWith (𝓡 2) S 𝓘(ℝ,V) V 𝓘(ℝ,ℝ) ℝ
    (ε:=fun _ => 1) hdim hC (fun _ => zero_lt_one) continuous_const
  obtain ⟨J,hJ,he,_,hR⟩ := ha.bs (clocked (formalArc hg hs hi))
    (arc_holonomic hg hs hi h0 h1)
  have eq (t : ℝ) (x : S) (ht : t ∈ ({0,1} : Set ℝ)) :
      J t x = linearBase g (smoothStep t,x) :=
    he.forall_mem principal_le_nhdsSet (t,x) ⟨ht,mem_univ _⟩
  have Hj (t : ℝ) : Immersion (𝓡 2) 𝓘(ℝ,V) (J t) ∞ :=
    ⟨hJ.uncurry_left 𝓘(ℝ,ℝ) (𝓡 2) 𝓘(ℝ,V) t,hR t⟩
  refine ⟨fun t => coordinates ∘ J t,⟨?_,fun t => immersion_to_coords _ (Hj t)⟩,?_,?_⟩
  · exact (coordinates.contMDiff (n:=∞)).comp hJ
  · funext x
    simp only [comp_apply,eq 0 x (by simp),smoothStep.zero,linearBase,
      sub_zero,one_smul,zero_smul,add_zero]
  · funext x
    simp only [comp_apply,eq 1 x (by simp),smoothStep.one,linearBase,
      sub_self,one_smul,zero_smul,zero_add]
    rfl

end SphereQ
end
#print axioms SphereQ.FieldPath.trans
#print axioms SphereQ.regular_from_field
