import FingerMotion

/-! # Exact tangents at the passage through the marked center -/
noncomputable section
open Set Function Filter Metric MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger.Shape
open Tubes (Section)

variable (K : Shape)

def cross : Film := K.moving (fun _ => K.initial) K.phase

theorem constant_shell : InShell K (fun _ => K.initial) := by
  have hh := K.scale_shell (σ:=fun _ => 1) contDiff_const
    (fun _ => ⟨zero_lt_one,le_rfl⟩)
  simpa only [at_one] using hh

theorem cross_film : FilmOn K K.cross := K.constant_shell.apply K.phase_smooth K.phase_range

theorem initial_zero : K.initial 0 = (-K.radius,0) := by
  have hh : (cap K.radius K.width K.elbow K.stop).w 0 = 0 := K.sizes.round.profile.pole
  simp [initial,surface,revolve,hh]

theorem cross_zero (t : ℝ) : K.cross t 0 = (K.pole t,0) := by
  simp only [cross,moving,comp_apply,K.initial_zero,slide,K.push_pole]

theorem cross_origin (t : ℝ) (p : P) (hp : ‖p‖ ≤ K.rim) :
    K.cross t p = 0 ↔ t = 1/2 ∧ p = 0 := by
  constructor
  · intro he
    have hh : (K.initial p).2 = 0 := congrArg Prod.snd he
    have hv : p = 0 := by
      by_contra hn
      have hx := K.sizes.round.profile.radius_pos ⟨norm_pos_iff.mpr hn,hp⟩
      have hu : ‖(K.initial p).2‖ = (cap K.radius K.width K.elbow K.stop).R ‖p‖ :=
        K.sizes.round.profile.image_radius hp
      rw [hh,norm_zero] at hu
      exact hx.ne hu
    subst p
    rw [K.cross_zero] at he
    exact ⟨(K.pole_zero_iff _).mp (congrArg Prod.fst he),rfl⟩
  rintro ⟨ht,rfl⟩
  rw [K.cross_zero,(K.pole_zero_iff t).mpr ht]
  rfl

theorem initial_depth (v : P) :
    fderiv ℝ (fun p => (K.initial p).1) 0 v = 0 := by
  let m := cap K.radius K.width K.elbow K.stop
  have hm : Profile m (K.radius/4) K.rim := K.sizes.round.profile
  have hd := ((hm.smooth (p:=(0:P)) (by simpa using K.rpos.le)).differentiableAt
    (by simp)).hasFDerivAt
  have hs := hd.snd.sub_const K.radius
  have he : fderiv ℝ (fun p => (K.initial p).1) 0 =
      (ContinuousLinearMap.snd ℝ P ℝ).comp (fderiv ℝ (revolve m) 0) := hs.fderiv
  rw [he,ContinuousLinearMap.comp_apply,hm.pole_deriv]
  rfl

theorem depth_speed (t : ℝ) (v : P) :
    fderiv ℝ (fun p => (K.cross t p).1) 0 v = 0 := by
  have hs : ContDiffAt ℝ ∞ K.initial (0:P) :=
    (K.constant_shell.smooth 0 0 (by simpa using K.rpos.le)).comp 0
      (f:=Prod.mk (0:ℝ)) (contDiffAt_const.prodMk contDiffAt_id)
  change fderiv ℝ (K.push (K.phase t) ∘ (fun p => (K.initial p).1)) 0 v = 0
  rw [fderiv_comp _ ((K.push_smooth _).differentiable (by simp) _)
      (hs.fst.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,K.initial_depth,map_zero]

theorem passage : Passage K.cross K.rim := by
  refine ⟨K.cross_origin,K.h,K.hpos.ne',?_⟩
  let s : ℝ := 1/2
  let A := fderiv ℝ (uncurry K.cross) (s,0)
  have hd := ((K.cross_film.smooth s 0 (by simpa using K.rpos.le)).differentiableAt
    (by simp)).hasFDerivAt
  have he : (fun t => (K.cross t 0).1) = K.pole := by funext t;rw [K.cross_zero]
  have h₀ : HasFDerivAt (fun t => (t,(0:P))) (ContinuousLinearMap.inl ℝ ℝ P) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const _ _)
  have h₁ : HasFDerivAt (fun p : P => (s,p)) (ContinuousLinearMap.inr ℝ ℝ P) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hax : HasFDerivAt (fun z : Section => (K.cross z.1 z.2).1)
      ((ContinuousLinearMap.fst ℝ ℝ P).comp A) (s,0) := hd.fst
  have ht (r : ℝ) : (A (r,0)).1 = r*K.h := by
    have hy := hax.comp s h₀
    have hh : fderiv ℝ (fun t => (K.cross t 0).1) s =
        ((ContinuousLinearMap.fst ℝ ℝ P).comp A).comp
          (ContinuousLinearMap.inl ℝ ℝ P) := hy.fderiv
    have ht' : fderiv ℝ K.pole s = ContinuousLinearMap.toSpanSingleton ℝ K.h :=
      K.pole_speed.hasFDerivAt.fderiv
    rw [he,ht'] at hh
    exact DFunLike.congr_fun hh.symm r
  have hp (p : P) : (A (0,p)).1 = 0 := by
    have hh : fderiv ℝ (fun v => (K.cross s v).1) 0 = _ := (hax.comp 0 h₁).fderiv
    have ht' := K.depth_speed s p
    rw [hh] at ht'
    exact ht'
  rintro ⟨r,p⟩
  change (A (r,p)).1 = K.h*r
  calc
    _ = (A (r,0) + A (0,p)).1 := by rw [← map_add];simp
    _ = _ := by rw [Prod.fst_add,ht,hp,add_zero,mul_comm]

@[simp] theorem cross_start : K.cross 0 = K.initial := by
  funext p; simp [cross,moving]

@[simp] theorem cross_end : K.cross 1 = K.slide 1 ∘ K.initial := by
  simp [cross,moving]

end SphereQ.Finger.Shape
end
#print axioms SphereQ.Finger.Shape.passage
