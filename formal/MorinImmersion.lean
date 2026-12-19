import MorinTangent
import SphereCrossing

/-!
# The compact halfway immersion on Mathlib's smooth sphere
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


variable {p v : Y} {f : ℝ → Y} {t : ℝ}

theorem pole_kernel (hf : HasDerivAt f v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere (f s))
    (h : radiusSq (f t) = 0) (hz : HasDerivAt (halfway 0 ∘ f) 0 t) : v = 0 := by
  have hp := hs.self_of_nhds.ne
  obtain ⟨hx,hy⟩ := axis h
  let α := fun X => factor 0 X * (2*root X/denom X)
  have hα : ContDiffAt ℝ ∞ α (f t) :=
    ((factor_smooth 0 hp).comp (f:=Prod.mk 0) _ (contDiffAt_const.prodMk contDiffAt_id)).mul
      ((contDiffAt_const.mul (root_smooth hp)).div (denom_smooth hp) (denom_pos hp).ne')
  have ha : α (f t) ≠ 0 := by
    have hr := root_pos hp
    have hd := denom_pos hp
    unfold α factor
    positivity
  have hH := axis_height hp h
  have hu : HasDerivAt (fun s => (f s).1) v.1 t := hf.fst
  have hw : HasDerivAt (fun s => (f s).2.1) v.2.1 t := hf.snd.fst
  have h1 : HasDerivAt (fun s => (halfway 0 (f s)).1) 0 t := hz.fst
  have h2 : HasDerivAt (fun s => (halfway 0 (f s)).2.1) 0 t := hz.snd.fst
  let a := fun X => α X * (radiusSq X-height X)
  let b := fun X => α X * (radiusSq X+height X)
  have hA : ContDiffAt ℝ ∞ a (f t) := hα.mul (radius_smooth.sub height_smooth).contDiffAt
  have hB : ContDiffAt ℝ ∞ b (f t) := hα.mul (radius_smooth.add height_smooth).contDiffAt
  have hu0 : v.1 = 0 := by
    have he : (fun s => (halfway 0 (f s)).1) =ᶠ[𝓝 t] (a ∘ f) * (fun s => (f s).1) :=
      Eventually.of_forall fun _ => by simp only [halfway,Pi.mul_apply,comp_apply,a,α];ring
    have hd := (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hf
    have hh := ((hd.mul hu).congr_of_eventuallyEq he).unique h1
    simp only [hx,mul_zero,zero_add,comp_apply,a,h,zero_sub] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero ha (neg_ne_zero.mpr hH))
  have hw0 : v.2.1 = 0 := by
    have he : (fun s => (halfway 0 (f s)).2.1) =ᶠ[𝓝 t] (b ∘ f) * (fun s => (f s).2.1) :=
      Eventually.of_forall fun _ => by simp only [halfway,Pi.mul_apply,comp_apply,b,α];ring
    have hd := (hB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hf
    have hh := ((hd.mul hw).congr_of_eventuallyEq he).unique h2
    simp only [hy,mul_zero,zero_add,comp_apply,b,h] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero ha hH)
  have hz0 := (radial_velocity hf hs).unique ((hu.pow 2).add (hw.pow 2))
  simp only [hu0,hw0,mul_zero,add_zero] at hz0
  exact Prod.ext hu0 (Prod.ext hw0 ((mul_eq_zero.mp hz0).resolve_left
    (mul_ne_zero (by norm_num) (hs.self_of_nhds.axis_ne h))))

def chart (t : ℝ) : Map := halfway t ∘ outward

theorem outward_on (x : S) : OnSphere (outward x) := by
  have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hh := congrArg (fun t : ℝ => t^2) h
  change ‖x.val‖^2 = (1:ℝ)^2 at hh
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,one_pow] at hh
  simp only [Real.norm_eq_abs,sq_abs] at hh
  exact hh

theorem smooth : Smooth chart := by
  intro z
  let q : ℝ × S → ℝ × Y := fun z => (z.1,outward z.2)
  have hq : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,ℝ × Y) ∞ q :=
    contMDiff_fst.prodMk_space (outward_regular.1.comp contMDiff_snd)
  exact (halfway_smooth z.1 (outward_on z.2).ne).contMDiffAt.comp z (hq z)

theorem imm_zero : Imm (chart 0) := by
  refine ⟨smooth.slice 0, fun x => (inj_iff _ _ (smooth.slice 0 x)).mpr ?_⟩
  let u := outward ∘ param x
  let p := ctr x
  have h₀ := (inj_iff outward x (outward_regular.1 x)).mp (outward_regular.2 x)
  have hu : ContDiffAt ℝ ∞ u p := stereo_deriv outward_regular.1 x
  have hm := ((smooth.slice 0).comp (param_smooth x)).contDiff
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let g := fun t : ℝ => p + t • v
  have hg : HasDerivAt g v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p).congr_deriv (one_smul _ _)
  have hd := (hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hg (by simp [g])
  have hh := (hm.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hg (by simp [g])
  have he : HasDerivAt (halfway 0 ∘ (u ∘ g)) 0 0 := hh.congr_deriv hv
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), OnSphere ((u ∘ g) t) :=
    Eventually.of_forall (fun _ => outward_on _)
  have hz : fderiv ℝ u p v = 0 := by
    rcases (radius_nonneg ((u ∘ g) 0)).eq_or_lt with h|h
    · exact pole_kernel hd hs h.symm he
    · exact off_kernel hd hs h he
  exact h₀ (hz.trans (map_zero _).symm)

end SphereQ.Morin
end
#print axioms SphereQ.Morin.imm_zero
