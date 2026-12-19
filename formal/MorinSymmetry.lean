import MorinCrossing
import SphereMinimum

/-!
# Reflection symmetry of the halfway deformation

Rotating the horizontal coordinates a quarter-turn and reversing the cylinder
height conjugates the movie at time t to the movie at time -t. A
half-turn about the vertical axis relates the reflected round sphere
to the specified inward parametrization.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


def turn (p : Y) : Y := (-p.2.1,p.1,-p.2.2)

def swap : Y →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.2.1,-p.1,p.2.2)
    map_add' := by intros; simp [add_comm]
    map_smul' := by intros; simp }

theorem swap_inj : Injective swap :=
  by
  intro x y h
  change (x.2.1,-x.1,x.2.2) = (y.2.1,-y.1,y.2.2) at h
  simp at h
  exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)

theorem turn_smooth : ContDiff ℝ ∞ turn := by unfold turn;fun_prop

theorem turn_norm (v : V) : ‖vector (turn (coordinates v))‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  change (-v 1)^2+v 0^2+(-v 2)^2 = _
  ring

def flip (x : S) : S :=
  ⟨vector (turn (outward x)),mem_sphere_zero_iff_norm.mpr ((turn_norm x.val).trans
    (mem_sphere_zero_iff_norm.mp x.property))⟩

theorem flip_out (x : S) : outward (flip x) = turn (outward x) := coord_vec _

theorem flip_flip (x : S) : flip (flip (flip (flip x))) = x := by
  apply outward_inj
  rw [flip_out,flip_out,flip_out,flip_out]
  simp [turn]

theorem flip_inj : Injective flip := LeftInverse.injective (g:=flip ∘ flip ∘ flip) flip_flip

theorem flip_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ flip := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  apply ContMDiff.codRestrict_sphere
  exact vector.contMDiff.comp (turn_smooth.contMDiff.comp outward_regular.1)

theorem flip_rank (x : S) : Injective (mfderiv (𝓡 2) (𝓡 2) flip x) := by
  have h := flip_smooth.mdifferentiable (by simp)
  let g := flip ∘ flip ∘ flip
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ g := flip_smooth.comp (flip_smooth.comp flip_smooth)
  have he := mfderiv_comp x (hs.mdifferentiable (by simp) (flip x)) (h x)
  rw [show g ∘ flip = id from funext flip_flip,mfderiv_id] at he
  intro v w h'
  have h1 := DFunLike.congr_fun he v
  have h2 := DFunLike.congr_fun he w
  exact h1.trans ((congrArg (mfderiv (𝓡 2) (𝓡 2) g (flip x)) h').trans h2.symm)

theorem radius_turn (p : Y) : radiusSq (turn p) = radiusSq p := by simp [turn,radiusSq,add_comm]
theorem height_turn (p : Y) : height (turn p) = -height p := mul_neg _ _

theorem quad_turn (p : Y) : quad (turn p) = quad p := by
  rw [quad,radius_turn,height_turn,quad]
  simp only [turn];ring

theorem halfway_turn (t : ℝ) (p : Y) : halfway (-t) (turn p) = (-(halfway t p).2.1,(halfway t p).1,(halfway t p).2.2) := by
  have hw : weight (turn p) = weight p := by rw [weight,radius_turn,quad_turn,weight]
  have hr : radial (turn p) = radial p := by rw [radial,hw,radial]
  have hq : root (turn p) = root p := by rw [root,hr,root]
  have hd : denom (turn p) = denom p := by rw [denom,radius_turn,hr,quad_turn,denom]
  have hf : factor (-t) (turn p) = factor t p := by
    rw [factor,radius_turn,height_turn,hw,factor]
    simp only [turn]
    congr 1
    ring
  simp only [halfway,hf,radius_turn,height_turn,hr,hq,hd,quad_turn]
  simp only [turn]
  ext <;> ring

def mirror (f : Map) : Map := swap ∘ f ∘ flip

theorem mirror_time (t : ℝ) : mirror (chart t) = chart (-t) := by
  funext x
  have h := halfway_turn (-t) (outward x)
  rw [neg_neg] at h
  change swap (halfway t (outward (flip x))) = _
  rw [flip_out,h]
  change ((halfway (-t) (outward x)).1,- -(halfway (-t) (outward x)).2.1,
    (halfway (-t) (outward x)).2.2) = _
  rw [neg_neg]
  rfl

theorem imm_mirror {f : Map} (h : Imm f) : Imm (mirror f) := by
  have hg := h.1.comp flip_smooth
  refine ⟨swap.contMDiff.comp hg,fun x => ?_⟩
  change Injective (mfderiv (𝓡 2) 𝓘(ℝ,Y) (swap ∘ f ∘ flip) x)
  rw [mfderiv_comp x ((swap.contMDiff (n:=∞)).mdifferentiable (by simp) _)
    (hg.mdifferentiable (by simp) _),
    mfderiv_comp x (h.1.mdifferentiable (by simp) _) (flip_smooth.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv,swap.fderiv]
  exact swap_inj.comp ((h.2 _).comp (flip_rank x))

theorem joined_mirror {f g : Map} (h : Joined univ f g) : Joined univ (mirror f) (mirror g) := by
  obtain ⟨F,hF,rfl,rfl⟩ := h
  refine ⟨fun t => mirror (F t),⟨?_,fun t => ⟨imm_mirror (hF.good t).imm,?_,
    fun _ => mem_univ _⟩⟩,rfl,rfl⟩
  · exact swap.contMDiff.comp (hF.smooth.comp
      (contMDiff_fst.prodMk (flip_smooth.comp contMDiff_snd)))
  rintro Y p ⟨hi,he⟩
  exact (hF.good t).free (F t (flip (p 0))) (flip ∘ p)
    ⟨flip_inj.comp hi,fun i => swap_inj ((he i).trans (he 0).symm)⟩

def rotate (t : ℝ) : Y →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((1-2*t)*p.1-t*(1-t)*p.2.1,(1-2*t)*p.2.1+t*(1-t)*p.1,p.2.2)
    map_add' := by intro x y;ext <;> simp <;> ring
    map_smul' := by intro c x;ext <;> simp <;> ring }

theorem rotate_inj (t : ℝ) : Injective (rotate t) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y,z⟩ he
  have hx : (1-2*t)*x-t*(1-t)*y = 0 := congrArg Prod.fst he
  have hy : (1-2*t)*y+t*(1-t)*x = 0 := congrArg (fun V : Y => V.2.1) he
  have h : (1-2*t)^2+(t*(1-t))^2 ≠ 0 := by
    intro h
    have h1 : 1-2*t = 0 := by nlinarith [sq_nonneg (t*(1-t))]
    rw [show t = 1/2 by linarith] at h
    norm_num at h
  have h₁ : ((1-2*t)^2+(t*(1-t))^2)*x = 0 := by
    linear_combination (1-2*t)*hx+t*(1-t)*hy
  have h₂ : ((1-2*t)^2+(t*(1-t))^2)*y = 0 := by
    linear_combination (1-2*t)*hy-t*(1-t)*hx
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left h)
    (Prod.ext ((mul_eq_zero.mp h₂).resolve_left h) (show z = 0 from congrArg (fun V : Y => V.2.2) he))

theorem round_mirror : Joined univ (mirror outward) inward := by
  let G : Movie := fun _ => mirror outward
  have hG : Regular G :=
    ⟨(imm_mirror outward_regular).1.comp contMDiff_snd,fun _ => imm_mirror outward_regular⟩
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Y => rotate z.1 z.2) := by
    change ContDiff ℝ ∞ (fun z : ℝ × Y =>
      ((1-2*z.1)*z.2.1-z.1*(1-z.1)*z.2.2.1,(1-2*z.1)*z.2.2.1+z.1*(1-z.1)*z.2.1,z.2.2.2))
    fun_prop
  have hR := hG.post (v:=fun t => rotate t) hs
    (fun t p => by rw [(rotate t).fderiv];exact rotate_inj _)
  refine ⟨_,⟨hR.1,fun t => ⟨hR.2 t,free_of_injective
    ((rotate_inj t).comp (swap_inj.comp (outward_inj.comp flip_inj))),fun _ => mem_univ _⟩⟩,?_,?_⟩
  · funext x
    let p := mirror outward x
    change ((1-2*0)*p.1-0*(1-0)*p.2.1,(1-2*0)*p.2.1+0*(1-0)*p.1,p.2.2) = p
    simp
  funext x
  change rotate 1 (swap (outward (flip x))) = -(outward x)
  rw [flip_out]
  let p := outward x
  have hh : swap (turn p) = (p.1,p.2.1,-p.2.2) := by
    change (p.1,- -p.2.1,-p.2.2) = _
    rw [neg_neg]
  rw [hh]
  change ((1-2*1)*p.1-1*(1-1)*p.2.1,(1-2*1)*p.2.1+1*(1-1)*p.1,-p.2.2) = -p
  norm_num
  rfl

end SphereQ.Morin
end
