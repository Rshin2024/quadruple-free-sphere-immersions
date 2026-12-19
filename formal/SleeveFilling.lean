import SleeveRelative

/-!
# Realizing the transported transverse derivatives

Start with the affine transverse approximation. The foot correction is
the nonlinear remainder at q = 1. Both endpoint corrections vanish to
first order on each transverse origin. This enforces the original
parametrizations without changing the prescribed spatial derivative.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

variable {M : Square → Full}

def affine (A : Axis) (M : Square → Full) (t : ℝ) (z : Section) :=
  A t z.1 + lateral M t z.1 z.2

def capped (A : Axis) (H : Foot) (M : Square → Full) (t : ℝ) (z : Section) :=
  affine A M t z + (H t z.2 - affine A M t (1,z.2))

def fill (A : Axis) (H : Foot) (B₀ B₁ : Chart) (M : Square → Full) (t : ℝ) (z : Section) :=
  capped A H M t z + (1-t) • (B₀ z - capped A H M 0 z) +
    t • (B₁ z - capped A H M 1 z)

theorem affine_smooth (ha : ContDiff ℝ ∞ (uncurry A)) (h : FramePath A H B₀ B₁ M) :
    ContDiff ℝ ∞ (uncurry (affine A M)) := by
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Section => (z.1,z.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact (ha.comp hq).add ((h.lateral_smooth.comp hq).clm_apply contDiff_snd.snd)

theorem capped_smooth (h : Input A H B₀ B₁ room d b c) (hm : FramePath A H B₀ B₁ M) :
    ContDiff ℝ ∞ (uncurry (capped A H M)) := by
  have ha := affine_smooth h.axes hm
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Section => (z.1,(1:ℝ),z.2.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)
  exact ha.add ((h.feet.comp (contDiff_fst.prodMk contDiff_snd.snd)).sub (ha.comp hg))

theorem fill_smooth (h : Input A H B₀ B₁ room d b c) (hm : FramePath A H B₀ B₁ M) :
    ContDiff ℝ ∞ (uncurry (fill A H B₀ B₁ M)) := by
  have hc := capped_smooth h hm
  have h₀ := (h.left.smooth.sub (slice_smooth hc 0)).comp
    (contDiff_snd (E:=ℝ) (F:=Section))
  have h₁ := (h.right.smooth.sub (slice_smooth hc 1)).comp
    (contDiff_snd (E:=ℝ) (F:=Section))
  exact (hc.add ((contDiff_const.sub contDiff_fst).smul h₀)).add (contDiff_fst.smul h₁)

theorem capped_axis (h : Input A H B₀ B₁ room d b c) (M : Square → Full) (ht : t ∈ I)
    (q : ℝ) : capped A H M t (q,0) = A t q := by simp [capped,affine,h.finish t ht]

theorem fill_axis (h : Input A H B₀ B₁ room d b c) (M : Square → Full)
    (ht : t ∈ I) (hq : q ∈ I) : fill A H B₀ B₁ M t (q,0) = A t q := by
  simp [fill,capped_axis h M ht,capped_axis h M zero_mem,capped_axis h M one_mem,
    h.left.axis _ hq,h.right.axis _ hq]

theorem fill_foot (h : Input A H B₀ B₁ room d b c) (M : Square → Full)
    (t : ℝ) {p : P} (hp : ‖p‖ ≤ c) : fill A H B₀ B₁ M t (1,p) = H t p := by
  simp [fill,capped,h.left.foot p hp,h.right.foot p hp]

theorem foot_lateral (hm : FramePath A H B₀ B₁ M) (ht : t ∈ I) :
    lateral M t 1 = fderiv ℝ (H t) 0 := by
  apply ContinuousLinearMap.ext
  intro p
  change M (t,1) (0,p) = _
  rw [hm.foot t ht,capFrame,columns_apply]
  simp

theorem affine_plane (A : Axis) (M : Square → Full) (t q : ℝ) :
    HasFDerivAt (fun p => affine A M t (q,p)) (lateral M t q) 0 :=
  (lateral M t q).hasFDerivAt.const_add (A t q)

theorem capped_plane (h : Input A H B₀ B₁ room d b c) (hm : FramePath A H B₀ B₁ M)
    (ht : t ∈ I) (q : ℝ) :
    HasFDerivAt (fun p => capped A H M t (q,p)) (lateral M t q) 0 := by
  have hd := ((slice_smooth h.feet t).differentiable (by simp) 0).hasFDerivAt
  have hr := (affine_plane A M t q).add (hd.sub (affine_plane A M t 1))
  rw [foot_lateral hm ht,sub_self,add_zero] at hr
  exact hr

theorem fill_plane (h : Input A H B₀ B₁ room d b c) (hm : FramePath A H B₀ B₁ M)
    (ht : t ∈ I) (hq : q ∈ I) : plane (fill A H B₀ B₁ M t) q = lateral M t q := by
  have eh (s : ℝ) (B : Chart) (he : End A H room d b c s B)
      (hM : M (s,q) = fderiv ℝ B (q,0)) :
      HasFDerivAt (fun p => B (q,p)) (lateral M s q) 0 := by
    have hg := he.smooth.comp (f:=Prod.mk q) (contDiff_const.prodMk contDiff_id)
    have hl : lateral M s q = plane B q := by
      apply ContinuousLinearMap.ext
      intro p
      rw [plane_at he.smooth]
      change M (s,q) (0,p) = _
      rw [hM]
    rw [hl]
    exact (hg.differentiable (by simp) 0).hasFDerivAt
  have h₀ := (eh 0 B₀ h.left (hm.left q hq)).sub (capped_plane h hm zero_mem q)
  have h₁ := (eh 1 B₁ h.right (hm.right q hq)).sub (capped_plane h hm one_mem q)
  have hs := ((capped_plane h hm ht q).add (h₀.const_smul (1-t))).add (h₁.const_smul t)
  simp only [sub_self,smul_zero,add_zero] at hs
  exact hs.fderiv

theorem fill_derivative (h : Input A H B₀ B₁ room d b c) (hm : FramePath A H B₀ B₁ M)
    (ht : t ∈ I) (hq : q ∈ I) :
    fderiv ℝ (fill A H B₀ B₁ M t) (q,0) = M (t,q) := by
  rw [axis_derivative (slice_smooth (fill_smooth h hm) t) h.axes
    (fun _ hq => fill_axis h M ht hq) hq,fill_plane h hm ht hq,hm.split ht hq]

structure Filling (A : Axis) (H : Foot) (B₀ B₁ : Chart) (c : ℝ) (B : Solid) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry B)
  left : B 0 = B₀
  right : B 1 = B₁
  axis : ∀ t ∈ I, ∀ q ∈ I, B t (q,0) = A t q
  foot : ∀ t ∈ I, ∀ p, ‖p‖ ≤ c → B t (1,p) = H t p
  rank : ∀ t ∈ I, ∀ q ∈ I, Injective (fderiv ℝ (B t) (q,0))

theorem Input.filling (h : Input A H B₀ B₁ room d b c) :
    ∃ B : Solid, Filling A H B₀ B₁ c B := by
  obtain ⟨M,hm⟩ := h.extend_frames
  refine ⟨fill A H B₀ B₁ M,fill_smooth h hm,?_,?_,fun _ ht _ hq => fill_axis h M ht hq,
    fun _ _ _ hp => fill_foot h M _ hp,?_⟩
  · funext z
    simp [fill]
  · funext z
    simp [fill]
  · intro t ht q hq
    rw [fill_derivative h hm ht hq]
    exact hm.rank t ht q hq

end SphereQ.Sleeves
end
