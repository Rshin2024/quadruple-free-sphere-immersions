import LoopRules

/-!
# The derivative at the inclusion and its positive completion

A radial derivative is identity on the tangent plane and zero in the
radial direction. Its explicit cofactor completion is identity on all
of three-space. Ordered Gram-Schmidt therefore leaves the two endpoints
of a based loop fixed.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open Orthogonalize

theorem tangent_identity (x : S) (v : V) (hv : ⟪v,x.val⟫ = 0) :
    gradient outward x v = v := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : v ∈ (LinearMap.range (mvfderiv (𝓡 2) unit x).toLinearMap) := by
    rw [range_mvfderiv_subtypeVal (n:=2) x]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv
  obtain ⟨w,hw⟩ := hr
  have h := congrFun (gradient_eq outward_regular) x
  rw [deriv_out] at h
  rw [← hw]
  exact DFunLike.congr_fun h w

theorem gradient_projection (x : S) (v : V) :
    gradient outward x v = v - ⟪v,x.val⟫ • x.val := by
  have he := tangent_identity x (v-⟪v,x.val⟫ • x.val) (by
    rw [inner_sub_left,real_inner_smul_left,unit_sphere,mul_one,sub_self])
  rw [map_sub,map_smul,gradient_zero outward_regular,smul_zero,sub_zero] at he
  exact he

theorem proj_col (x : S) (i : Fin 3) : gradient outward x (basis i) =
    basis i - x.val i • x.val := by
  rw [gradient_projection,show ⟪basis i,x.val⟫ = x.val i by
    simpa only [EuclideanSpace.basisFun_apply,basis] using
      EuclideanSpace.basisFun_inner (Fin 3) ℝ x.val i]

theorem normal_out (x : S) : Orthogonalize.normal (gradient outward x) x.val = x.val := by
  simp only [Orthogonalize.normal,cof,proj_col]
  ext i
  fin_cases i <;> simp [wedge,triple,basis] <;> ring

theorem complete_out (x : S) : complete (gradient outward x) x.val = ContinuousLinearMap.id ℝ V := by
  apply ContinuousLinearMap.ext
  intro v
  rw [complete_apply,normal_out,gradient_projection,sub_add_cancel]
  rfl

theorem qr_id : qr (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ V := by
  have hu (i : Fin 3) : Orthogonalize.normalize (basis i) = basis i := by
    simp [Orthogonalize.normalize,basis]
  have hv : ⟪basis 0,basis 1⟫ = 0 := by simp [dot]
  have hw : wedge (basis 0) (basis 1) = basis 2 := by
    ext i
    fin_cases i <;> simp [wedge,triple,basis]
  simp only [qr,frame,ortho,reject,ContinuousLinearMap.id_apply,hu,hv,zero_smul,
    sub_zero,hw]
  apply ContinuousLinearMap.ext
  intro v
  rw [cols_apply]
  exact (expansion (ContinuousLinearMap.id ℝ V) v).symm

def rotations (f : Map) (x : S) := qr (complete (gradient f x) x.val)

theorem rotations_out (x : S) : rotations outward x = ContinuousLinearMap.id ℝ V := by
  rw [rotations,complete_out,qr_id]

theorem rotation_pos {f : Map} (h : Imm f) (x : S) :
    0 < (complete (gradient f x) x.val).det :=
  complete_pos (gradient_mono h) (gradient_zero h) x

theorem rotation_rot {f : Map} (h : Imm f) (x : S) : Rot (rotations f x) :=
  qr_rot (rotation_pos h x)

end SphereQ.Loops
end
