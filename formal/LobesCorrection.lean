import LobesFrame

/-!
# A relative path of formal derivatives

Take any unrestricted path of tangent monomorphisms between the two
immersions. Complete it to a path B of invertible matrices. At x,
compose B(t,x) with B(t,fold x)⁻¹ B(0,fold x). On the fixed region this
cancels the time dependence. At both endpoints the correction is the
identity because the fold lands where the two endpoint maps agree.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace

variable {H : ℝ → S → Mat} {A B : S → Mat} {f g : S → V}

theorem path_reverse (h : FieldPath A B) : FieldPath B A := by
  obtain ⟨F,hs,hi,h0,h1⟩ := h
  have hφ : ContMDiff Scene Scene ∞ (fun z : ℝ × S => (1-z.1,z.2)) :=
    ((contMDiff_const (c := (1:ℝ))).sub contMDiff_fst).prodMk contMDiff_snd
  exact ⟨fun t => F (1-t),ContMDiff.comp (f := fun z : ℝ × S => (1-z.1,z.2)) hs hφ,
    fun _ => hi _,by simpa using h1,by simpa using h0⟩

def correct (H : ℝ → S → Mat) (t : ℝ) (x : S) : Mat :=
  (H t x).comp ((H t (fold x)).inverse.comp (H 0 (fold x)))

theorem correct_smooth (hs : Moving H) (hi : ∀ t x, (H t x).IsInvertible) :
    Moving (correct H) := by
  have hr : Moving (fun t x => H t (fold x)) :=
    hs.comp (f := fun z : ℝ × S => (z.1,fold z.2)) (contMDiff_fst.prodMk
      (fold_smooth.comp contMDiff_snd))
  have hu : Moving (fun _ x => H 0 (fold x)) :=
    hs.comp (f := fun z : ℝ × S => ((0:ℝ),fold z.2)) (contMDiff_const.prodMk
      (fold_smooth.comp contMDiff_snd))
  exact hs.clm_comp ((moving_inverse hr (fun _ _ => hi _ _)).clm_comp hu)

theorem correct_mono (hi : ∀ t x, (H t x).IsInvertible) (t : ℝ) :
    BundleMono (correct H t) := by
  intro x v _ he
  have hin : Injective (correct H t x) := (hi t x).injective.comp
    ((hi t (fold x)).inverse.injective.comp (hi 0 (fold x)).injective)
  exact hin (he.trans (map_zero _).symm)

theorem correct_start (hi : ∀ t x, (H t x).IsInvertible) :
    correct H 0 = H 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [correct,ContinuousLinearMap.comp_apply,(hi _ _).inverse_apply_self]

theorem correct_end (hi : ∀ t x, (H t x).IsInvertible)
    (hend : ∀ x, H 0 (fold x) = H 1 (fold x)) :
    correct H 1 = H 1 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [correct,ContinuousLinearMap.comp_apply,hend,(hi _ _).inverse_apply_self]

theorem correct_fixed (hi : ∀ t x, (H t x).IsInvertible) {x : S} (hx : lat x ≤ 1/8)
    (t : ℝ) : correct H t x = H 0 x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [correct,ContinuousLinearMap.comp_apply,fold_fixed hx,(hi _ _).self_apply_inverse]

theorem radial_agreement (he : ∀ x, lat x < 1/4 → f x = g x)
    {x : S} (hx : lat x < 1/4) : radialD f x = radialD g x := by
  have ht : Tendsto radial (𝓝 (unit x)) (𝓝 x) := by
    simpa only [radial_unit] using (radial_smooth x).continuousAt.tendsto
  have h : f ∘ radial =ᶠ[𝓝 (unit x)] g ∘ radial := by
    filter_upwards [(lat_cont.continuousAt.tendsto.comp ht).eventually
      (eventually_lt_nhds hx)] with y hy
    exact he _ hy
  exact h.fderiv_eq

def Extends (A : S → Mat) (f : S → V) :=
  ∀ x, (A x).comp (mvfderiv (𝓡 2) unit x) = mvfderiv (𝓡 2) f x

theorem framed_extends (hf : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ f)
    {t : ℝ} (h : H t = radialD f) : Extends (framed H t) f := by
  intro x
  rw [← radialD_tangent hf]
  apply ContinuousLinearMap.ext
  intro v
  rw [framed,ContinuousLinearMap.comp_apply,frame_tangent _ _ _ (unit_tangent x v),h]
  rfl

/-- A full formal derivative path fixed on an open neighborhood of
the complementary hemisphere. -/
theorem relative_field (hf : Immersion (𝓡 2) 𝓘(ℝ,V) f ∞)
    (hg : Immersion (𝓡 2) 𝓘(ℝ,V) g ∞)
    (he : ∀ x, lat x < 1/4 → f x = g x) :
    ∃ L : ℝ → S → Mat, Moving L ∧ (∀ t, BundleMono (L t)) ∧
      Extends (L 0) f ∧ Extends (L 1) g ∧
      ∀ t x, lat x ≤ 1/8 → L t x = L 0 x := by
  obtain ⟨F,hs,hi,h0,h1⟩ := (tangent_deformation hf).trans (path_reverse (tangent_deformation hg))
  have hin (t x) : (framed F t x).IsInvertible := frame_invertible (hi t) x
  have hend (x) : framed F 0 (fold x) = framed F 1 (fold x) := by
    rw [framed,framed,h0,h1,radial_agreement he (fold_image x)]
  refine ⟨correct (framed F),correct_smooth (moving_framed hs) hin,correct_mono hin,?_,?_,?_⟩
  · rw [correct_start hin]
    exact framed_extends hf.contMDiff h0
  · rw [correct_end hin hend]
    exact framed_extends hg.contMDiff h1
  · intro t x hx
    rw [correct_start hin]
    exact correct_fixed hin hx t

end SphereQ.Lobes
