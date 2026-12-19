import SmaleData
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extending the derivative of a sphere map

Extend the map radially off the sphere. Its ordinary derivative is a
smooth field of three-by-three matrices, annihilates the radial direction
and restricts to the original manifold differential. The extension need
only be smooth at points on the unit sphere.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SphereQ

abbrev unit : S → V := Subtype.val

theorem unit_length (x : S) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

theorem normed_on {v : V} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ sphere (0:V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

def radial (x : V) : S :=
  if h : x = 0 then Classical.choice (NormedSpace.sphere_nonempty (E:=V) |>.mpr zero_le_one).to_subtype
  else ⟨‖x‖⁻¹ • x,normed_on h⟩

theorem radial_val {v : V} (h : v ≠ 0) : unit (radial v) = ‖v‖⁻¹ • v := by
  unfold radial
  rw [dif_neg h]

@[simp] theorem radial_pos (x : S) {t : ℝ} (ht : 0 < t) : radial (t • unit x) = x := by
  have hn := ne_zero_of_mem_unit_sphere x
  apply Subtype.ext
  change unit (radial _) = x.val
  rw [radial_val (smul_ne_zero ht.ne' hn),norm_smul,Real.norm_of_nonneg ht.le,
    show ‖unit x‖ = 1 from unit_length x,mul_one,inv_smul_smul₀ ht.ne']

@[simp] theorem radial_unit (x : S) : radial (unit x) = x := by
  simpa using radial_pos x zero_lt_one

private def squeeze (x : S) (v : V) :=
  unit x + Real.smoothTransition (2 - 8 * ‖v - unit x‖^2) • (v - unit x)

private theorem squeeze_ne (x : S) (v : V) : squeeze x v ≠ 0 := by
  let w := Real.smoothTransition (2 - 8 * ‖v - unit x‖^2)
  have hw : w * ‖v - unit x‖ < 1 := by
    rcases le_or_gt 1 ‖v - unit x‖ with h|h
    · have he : w = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
      simp [he]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h
  intro hz
  have he : w • (v-unit x) = -unit x := eq_neg_of_add_eq_zero_right hz
  have hn := congrArg norm he
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ w from Real.smoothTransition.nonneg _),
    norm_neg,show ‖unit x‖=1 from unit_length x] at hn
  exact hw.ne hn

private theorem squeeze_smooth (x : S) : ContDiff ℝ ∞ (squeeze x) := by
  have hv : ContDiff ℝ ∞ (fun v : V => v - unit x) := contDiff_id.sub contDiff_const
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (hv.norm_sq ℝ)))).smul hv)

private theorem squeeze_near (x : S) : squeeze x =ᶠ[𝓝 (unit x)] id := by
  filter_upwards [Metric.ball_mem_nhds (unit x) (by norm_num : 0 < (1:ℝ)/4)] with v hv
  rw [Metric.mem_ball,dist_eq_norm] at hv
  unfold squeeze
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (v-unit x)] :
    1 ≤ 2 - 8 * ‖v-unit x‖^2),one_smul,add_sub_cancel,id_eq]

theorem radial_smooth (x : S) :
    ContMDiffAt 𝓘(ℝ,V) (𝓡 2) ∞ radial (unit x) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hq := squeeze_smooth x
  have h : ContDiff ℝ ∞ (fun v => ‖squeeze x v‖⁻¹ • squeeze x v) :=
    ((hq.norm ℝ (squeeze_ne x)).inv (fun v => norm_ne_zero_iff.mpr (squeeze_ne x v))).smul hq
  have hc := h.contMDiff.codRestrict_sphere (n:=2) (fun v => normed_on (squeeze_ne x v))
  apply (hc (unit x)).congr_of_eventuallyEq
  filter_upwards [squeeze_near x] with v hv
  apply Subtype.ext
  change squeeze x v = v at hv
  have hz : v ≠ 0 := by rw [← hv]; exact squeeze_ne x v
  change unit (radial v) = ‖squeeze x v‖⁻¹ • squeeze x v
  rw [radial_val hz,hv]

theorem unit_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ unit := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere

def radialD (g : S → V) (x : S) : Mat := fderiv ℝ (g ∘ radial) (unit x)

variable {g : S → V} (hs : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
include hs
theorem extension_smooth (x : S) : ContDiffAt ℝ ∞ (g ∘ radial) (unit x) :=
  ((hs _).comp (unit x) (radial_smooth x)).contDiffAt

theorem radialD_field : field (radialD g) := by
  intro x
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (g ∘ radial)) (unit x) :=
    (extension_smooth hs x).fderiv_right (by simp)
  exact h.contMDiffAt.comp x (unit_smooth x)

theorem annihilates (x : S) : radialD g x (unit x) = 0 := by
  have h := ((extension_smooth hs x).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => t • unit x) (unit x) 1 :=
    ((hasDerivAt_id' (1:ℝ)).smul_const (unit x)).congr_deriv (one_smul _ _)
  have hc := h.comp_hasDerivAt_of_eq 1 hd (one_smul _ _).symm
  have heq : ((g ∘ radial) ∘ fun t : ℝ => t • unit x) =ᶠ[𝓝 1] fun _ => g x := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    simp only [comp_apply,radial_pos x ht]
  exact hc.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq heq)

theorem radialD_tangent (x : S) :
    (radialD g x).comp (mvfderiv (𝓡 2) unit x) = mvfderiv (𝓡 2) g x := by
  have h1 := (extension_smooth hs x).differentiableAt (by simp)
  have h2 := (unit_smooth x).mdifferentiableAt (by simp)
  have he : (g ∘ radial) ∘ unit = g := funext fun z => by simp
  have hk := mfderiv_comp x (g:=g ∘ radial) (f:=unit) h1.mdifferentiableAt h2
  rw [he] at hk
  rw [mfderiv_eq_fderiv] at hk
  exact hk.symm

theorem radialD_mono (hi : ∀ x, Injective (mvfderiv (𝓡 2) g x)) : BundleMono (radialD g) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  intro x v hv hzero
  have hr : v ∈ (LinearMap.range (mvfderiv (𝓡 2) unit x).toLinearMap) := by
    rw [range_mvfderiv_subtypeVal (n:=2) x]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv
  obtain ⟨w,rfl⟩ := hr
  have hz : mvfderiv (𝓡 2) g x w = 0 := by
    rw [← radialD_tangent hs x]
    exact hzero
  rw [hi x (hz.trans (map_zero _).symm),map_zero]

end SphereQ
end
#print axioms SphereQ.radialD_field
#print axioms SphereQ.annihilates
#print axioms SphereQ.radialD_tangent
#print axioms SphereQ.radialD_mono
