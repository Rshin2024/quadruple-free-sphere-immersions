import LoopProjection

/-!
# Smooth orthogonalization in space and time

The auxiliary linear maps are functions on fixed vector spaces. The
two normalizing denominators in QR are positive throughout the moving
family. The straight interpolation fixes the tangent derivatives of
the outward inclusion at both time ends.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open Orthogonalize

def crossL : V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => LinearMap.toContinuousLinearMap {
      toFun := wedge u
      map_add' := wedge_add_right u
      map_smul' := fun c v => wedge_smul_right c u v }
    map_add' := by
      intro u v;apply ContinuousLinearMap.ext;intro w;exact wedge_add_left u v w
    map_smul' := by
      intro c u;apply ContinuousLinearMap.ext;intro w;exact wedge_smul_left c u w }

theorem complete_smooth : ContDiff ℝ ∞ (fun z : Mat × V => complete z.1 z.2) := by
  have hu (j : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V => z.1 (basis j)) :=
    contDiff_fst.clm_apply contDiff_const
  have hv (j : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V => z.2 j) :=
    (EuclideanSpace.proj j (𝕜:=ℝ)).contDiff.comp contDiff_snd
  have hc (i j l : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V =>
      z.2 i • wedge (z.1 (basis j)) (z.1 (basis l))) :=
    (hv i).smul ((crossL.contDiff.comp (hu j)).clm_apply (hu l))
  have hn : ContDiff ℝ ∞ (fun z : Mat × V => Orthogonalize.normal z.1 z.2) :=
    ((hc 0 1 2).add (hc 1 2 0)).add (hc 2 0 1)
  have hh (i : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V =>
      z.1 (basis i) + z.2 i • Orthogonalize.normal z.1 z.2) :=
    (hu i).add ((hv i).smul hn)
  exact (((put 0).contDiff.comp (hh 0)).add ((put 1).contDiff.comp (hh 1))).add
    ((put 2).contDiff.comp (hh 2))

theorem normalize_at {v : V} (hv : v ≠ 0) : ContDiffAt ℝ ∞ Orthogonalize.normalize v :=
  ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem qr_at {M : Mat} (h : 0 < M.det) : ContDiffAt ℝ ∞ qr M := by
  rw [det_formula] at h
  have hi (i : Fin 3) : ContDiffAt ℝ ∞ (fun A : Mat => A (basis i)) M :=
    contDiffAt_id.clm_apply contDiffAt_const
  have hx : ContDiffAt ℝ ∞ (fun A : Mat => Orthogonalize.normalize (A (basis 0))) M :=
    (normalize_at (first_ne h)).comp M (f:=fun A : Mat => A (basis 0)) (hi 0)
  have hh : ContDiffAt ℝ ∞ (fun A : Mat => reject (A (basis 0)) (A (basis 1))) M :=
    (hi 1).sub ((hx.inner ℝ (hi 1)).smul hx)
  have hy : ContDiffAt ℝ ∞ (fun A : Mat => ortho (A (basis 0)) (A (basis 1))) M :=
    (normalize_at (reject_ne h)).comp M (f:=fun A : Mat => reject (A (basis 0)) (A (basis 1))) hh
  have hz := (crossL.contDiff.contDiffAt.comp M hx).clm_apply hy
  exact (((put 0).contDiff.contDiffAt.comp M hx).add
    ((put 1).contDiff.contDiffAt.comp M hy)).add ((put 2).contDiff.contDiffAt.comp M hz)

variable {F : Movie}

theorem rot_reg {g : ℝ × S → Mat} (h : ContMDiff Scene 𝓘(ℝ,Mat) ∞ g)
    (hi : ∀ z, 0 < (g z).det) : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (qr ∘ g) :=
  fun z => (qr_at (hi z)).contMDiffAt.comp z (h z)

theorem complete_reg {g : ℝ × S → Mat} (h : ContMDiff Scene 𝓘(ℝ,Mat) ∞ g) :
    ContMDiff Scene 𝓘(ℝ,Mat) ∞ (fun z => complete (g z) z.2.val) := by
  let U := fun z : ℝ × S => (g z,z.2.val)
  have h1 : ContMDiff Scene 𝓘(ℝ,Mat × V) ∞ U :=
    h.prodMk_space (unit_smooth.comp contMDiff_snd)
  rw [show (fun z => complete (g z) z.2.val) =
    (fun p : Mat × V => complete p.1 p.2) ∘ U from rfl]
  exact SphereQ.Loops.complete_smooth.contMDiff.comp h1

theorem rotations_smooth (hf : Regular F) :
    ContMDiff Scene 𝓘(ℝ,Mat) ∞ (fun z : ℝ × S => rotations (F z.1) z.2) := by
  let g := fun z : ℝ × S => complete (gradient (F z.1) z.2) z.2.val
  have h : ContMDiff Scene 𝓘(ℝ,Mat) ∞ g := complete_reg (gradient_smooth hf.1)
  rw [show (fun z : ℝ × S => rotations (F z.1) z.2) = qr ∘ g from rfl]
  exact rot_reg h (fun z => rotation_pos (hf.2 z.1) z.2)

def moving (F : Movie) (z : Params × S) : Mat :=
  deform (gradient (F z.1.2)) (rotation (gradient (F z.1.2))) z.1.1 z.2

theorem moving_eq (F : Movie) (z : Params × S) : moving F z =
    (1-Real.smoothTransition z.1.1) • gradient (F z.1.2) z.2 +
    Real.smoothTransition z.1.1 • rotations (F z.1.2) z.2 := by
  have he (f : Map) : rotation (gradient f) = rotations f := by
    funext x; unfold rotation rotations; rfl
  rw [moving,he]
  rfl

theorem smooth_deformation {u v : Params × S → Mat} (hu : ContMDiff Box 𝓘(ℝ,Mat) ∞ u)
    (hv : ContMDiff Box 𝓘(ℝ,Mat) ∞ v) :
    ContMDiff Box 𝓘(ℝ,Mat) ∞ (fun z : Params × S =>
      (1-Real.smoothTransition z.1.1) • u z + Real.smoothTransition z.1.1 • v z) := by
  have h : ContMDiff Box 𝓘(ℝ,ℝ) ∞
      (fun z : Params × S => Real.smoothTransition z.1.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
  exact (((contMDiff_const (c:=(1:ℝ))).sub h).smul hu).add (h.smul hv)

theorem smooth_timepull {u : ℝ × S → Mat} (hu : ContMDiff Scene 𝓘(ℝ,Mat) ∞ u) :
    ContMDiff Box 𝓘(ℝ,Mat) ∞ (fun z : Params × S => u (z.1.2,z.2)) := by
  have hs : ContMDiff Box Scene ∞ (fun z : Params × S => (z.1.2,z.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  exact hu.comp hs

theorem moving_smooth (hf : Regular F) : ContMDiff Box 𝓘(ℝ,Mat) ∞ (moving F) := by
  rw [funext (moving_eq F)]
  exact smooth_deformation (smooth_timepull (gradient_smooth hf.1)) (smooth_timepull (rotations_smooth hf))

theorem moving_end {t : ℝ} (hs : F t = outward) (s : ℝ) :
    fromMat (fun x => moving F ((s,t),x)) = slopes F t := by
  rw [slopes,hs,deriv_out]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [fromMat,ContinuousLinearMap.comp_apply,moving_eq,hs,rotations_out,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,tangent_identity _ _ (unit_tangent x v),← add_smul,
    sub_add_cancel,one_smul]

theorem moving_mono (hf : Regular F) (z : Params) :
    BundleMono (fun x => moving F (z,x)) :=
  deform_mono (A:=gradient (F z.2)) (gradient_mono (hf.2 z.2)) (gradient_zero (hf.2 z.2)) z.1

theorem to_rotations (hf : Regular F) (h0 : F 0 = outward) (h1 : F 1 = outward) :
    Rel (slopes F) (fromPath (fun t => rotations (F t))) := by
  apply Rel.matrices (moving_smooth hf)
  · exact moving_mono hf
  · intro t
    have he : (fun x => moving F ((0,t),x)) = gradient (F t) := by
      funext x
      apply ContinuousLinearMap.ext;intro v
      simp [moving_eq,add_apply,smul_apply]
    rw [he]
    exact gradient_eq (hf.2 t)
  · intro t
    have he : (fun x => moving F ((1,t),x)) = rotations (F t) := by
      funext x
      apply ContinuousLinearMap.ext;intro v
      simp [moving_eq,add_apply,smul_apply]
    rw [he];rfl
  · exact moving_end h0
  · exact moving_end h1

end SphereQ.Loops
end
#print axioms SphereQ.Loops.to_rotations
