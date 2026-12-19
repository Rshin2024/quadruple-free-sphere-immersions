import RoomInverse
import EventExtension

/-!
# Deforming a normalized ambient germ

Only the nonlinear remainder is composed with a saturation map. The
resulting global Lipschitz estimate works simultaneously for every
interpolation parameter. The germ at full time is the originally
prescribed one.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology NNReal
namespace SphereQ.Rooms
open WallSwitch (Ambient)
open ChartMovie.Crossing (derivative_equiv saturation global_inverse)

def expand (f β : Y → Y) (t : ℝ) (x : Y) :=
  x + Real.smoothTransition t • (f (β x) - β x)

theorem approx {f β : Y → Y} {s : Set Y} {c K : ℝ≥0}
    (hf : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ Y) s c)
    (hβ : LipschitzWith K β) (hs : ∀ x, β x ∈ s) (t : ℝ) :
    ApproximatesLinearOn (expand f β t) (ContinuousLinearMap.id ℝ Y) univ (c*K) := by
  have h : LipschitzOnWith (c*K) ((f - id) ∘ β) univ :=
    hf.lipschitzOnWith.comp hβ.lipschitzOnWith (fun x _ => hs x)
  intro x hx y hy
  have he : expand f β t x - expand f β t y - (x-y) =
      Real.smoothTransition t • (((f-id) ∘ β) x - ((f-id) ∘ β) y) := by
    simp only [expand,comp_apply,Pi.sub_apply,id_eq,smul_sub]
    abel
  rw [ContinuousLinearMap.id_apply,he,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
    (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)

theorem expand_smooth {f β : Y → Y} (hf : ContDiff ℝ ∞ f) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (uncurry (expand f β)) :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
    (((hf.comp hβ).sub hβ).comp contDiff_snd))

theorem germ_path {f : Y → Y} (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ Y) 0) :
    ∃ G : Spatial, Family G ∧ G 0 = id ∧ G 1 =ᶠ[𝓝 0] f ∧ ∀ t, G t 0 = 0 := by
  let A := ContinuousLinearEquiv.refl ℝ Y
  obtain ⟨K,hK⟩ := saturation Y
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt (inv_pos.mpr A.nnnorm_symm_pos) K
  obtain ⟨s,hs,he⟩ := (hf.contDiffAt.hasStrictFDerivAt' hd (by simp)).approximates_deriv_on_nhds
    (Or.inr hc)
  obtain ⟨β,hβ,hLip,hid,hmem,_⟩ := hK _ hs
  let G := expand f β
  have hG := expand_smooth hf hβ
  have hgi (t : ℝ) : ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (G t) ∧ RightInverse g (G t) := by
    have h : ContDiff ℝ ∞ (G t) := hG.comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id)
    exact global_inverse (A:=A) h (approx he hLip hmem t) (by rw [mul_comm]; exact hc')
  have h0 : β 0 = 0 := hid.self_of_nhds
  refine ⟨G,⟨hG,?_,?_⟩,?_,?_,?_⟩
  · intro t
    obtain ⟨g,_,hl,hr⟩ := hgi t
    exact ⟨hl.injective,hr.surjective⟩
  · intro t x
    obtain ⟨g,hg,hl,_⟩ := hgi t
    have h : ContDiff ℝ ∞ (G t) := hG.comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id)
    exact (WallSwitch.Chart.of_inverse h hg hl).rank x
  · funext x
    simp [G,expand]
  · filter_upwards [hid] with x hx
    simp [G,expand,hx]
  intro t
  simp [G,expand,h0,hz]

def normalize (C : Ambient) (A : Iso) (x : Y) := A.symm (C.toWorld x - C.toWorld 0)

theorem normalized (C : Ambient) :
    ∃ A : Iso, fderiv ℝ C.toWorld 0 = A.toContinuousLinearMap ∧
      ∃ G : Spatial, Family G ∧ G 0 = id ∧ G 1 =ᶠ[𝓝 0] normalize C A ∧ ∀ t, G t 0 = 0 := by
  obtain ⟨A,hA⟩ := derivative_equiv C.smooth.contDiffAt (C.forward.rank 0) rfl
  refine ⟨A,hA.fderiv,germ_path ?_ ?_ ?_⟩
  · exact A.symm.contDiff.comp (C.smooth.sub contDiff_const)
  · simp [normalize]
  have hc := (A.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (hA.sub_const (C.toWorld 0)))
  exact hc.congr_fderiv (ContinuousLinearMap.ext (fun x => A.symm_apply_apply x))

end SphereQ.Rooms
end
