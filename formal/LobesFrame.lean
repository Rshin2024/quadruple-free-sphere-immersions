import LobesFold

/-!
# Completing a moving tangent monomorphism to a full frame

The projection kills the radial direction. The oriented cofactor
completion then gives an invertible ambient matrix without changing
any value on the tangent plane.
-/

noncomputable section
namespace SphereQ.Lobes
open Filter Topology Function Orthogonalize
open scoped ContDiff Manifold RealInnerProductSpace

def covector : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
def project (v : V) := ContinuousLinearMap.id ℝ V - (covector v).smulRight v
def frame (A : Mat) (x : V) := complete (A.comp (project x)) x

theorem project_smooth : ContDiff ℝ ∞ project :=
  contDiff_const.sub (covector.contDiff.smulRight contDiff_id)

theorem project_apply (x v : V) : project x v = v - ⟪v,x⟫ • x := by
  rw [real_inner_comm]
  rfl

theorem project_tangent {x v : V} (h : ⟪v,x⟫ = 0) : project x v = v := by
  rw [project_apply,h,zero_smul,sub_zero]

theorem project_normal (x : S) : project x.val x.val = 0 := by
  rw [project_apply,unit_sphere,one_smul,sub_self]

theorem frame_tangent (A : Mat) (x v : V) (hv : ⟪v,x⟫ = 0) : frame A x v = A v := by
  rw [frame,tangent _ _ _ hv,ContinuousLinearMap.comp_apply,project_tangent hv]

theorem frame_invertible {A : S → Mat} (hi : BundleMono A) (x : S) :
    (frame (A x) x.val).IsInvertible := by
  let B : S → Mat := fun y => (A y).comp (project y.val)
  have hb : BundleMono B := by
    intro y v hv h
    apply hi y v hv
    rwa [show B y = _ from rfl,ContinuousLinearMap.comp_apply,project_tangent hv] at h
  have hz (y : S) : B y y.val = 0 := by
    rw [show B y = _ from rfl,ContinuousLinearMap.comp_apply,project_normal,map_zero]
  have hin : Injective (frame (A x) x.val) := injective_of_pos (complete_pos hb hz x)
  have hs := (LinearMap.injective_iff_surjective
    (f := (frame (A x) x.val).toLinearMap)).mp hin
  exact ⟨(LinearEquiv.ofBijective _ ⟨hin,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem smooth_wedge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → V} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => wedge (a x) (b x)) := by
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun x => a x i * b x j - a x j * b x i) :=
    ((contDiff_euclidean.mp ha i).mul (contDiff_euclidean.mp hb j)).sub
      ((contDiff_euclidean.mp ha j).mul (contDiff_euclidean.mp hb i))
  exact (((h 1 2).smul contDiff_const).add
    ((h 2 0).smul contDiff_const)).add ((h 0 1).smul contDiff_const)

theorem smooth_completion : ContDiff ℝ ∞ (fun z : Mat × V => complete z.1 z.2) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V => z.1 (basis i)) :=
    contDiff_fst.clm_apply contDiff_const
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V => z.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hn : ContDiff ℝ ∞ (fun z : Mat × V => Orthogonalize.normal z.1 z.2) :=
    (((hv 0).smul (smooth_wedge (hc 1) (hc 2))).add
      ((hv 1).smul (smooth_wedge (hc 2) (hc 0)))).add
        ((hv 2).smul (smooth_wedge (hc 0) (hc 1)))
  have he (i : Fin 3) : ContDiff ℝ ∞ (fun z : Mat × V =>
      z.1 (basis i) + z.2 i • Orthogonalize.normal z.1 z.2) := (hc i).add ((hv i).smul hn)
  exact (((put 0).contDiff.comp (he 0)).add
    ((put 1).contDiff.comp (he 1))).add ((put 2).contDiff.comp (he 2))

theorem smooth_frame : ContDiff ℝ ∞ (fun z : Mat × V => frame z.1 z.2) :=
  smooth_completion.comp (f := fun z : Mat × V => (z.1.comp (project z.2),z.2))
    ((contDiff_fst.clm_comp (project_smooth.comp contDiff_snd)).prodMk contDiff_snd)

abbrev Moving (H : ℝ → S → Mat) := ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry H)
def framed (H : ℝ → S → Mat) (t : ℝ) (x : S) := frame (H t x) x.val

theorem moving_framed {H : ℝ → S → Mat} (h : Moving H) : Moving (framed H) :=
  smooth_frame.contMDiff.comp (f := fun z : ℝ × S => (H z.1 z.2,z.2.val))
    (h.prodMk_space (unit_smooth.comp contMDiff_snd))

theorem moving_inverse {H : ℝ → S → Mat} (h : Moving H) (hi : ∀ t x, (H t x).IsInvertible) :
    Moving (fun t x => (H t x).inverse) := by
  rintro ⟨t,x⟩
  exact ((hi t x).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp (t,x)
    (f := uncurry H) (h (t,x))

end SphereQ.Lobes
