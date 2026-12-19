import FingerMotion

/-!
# Flattening a small auxiliary profile

The source subdisk is reduced to the size of the old solid tube.
Thus convex interpolation with a flat disk never requires the long
part of the tube to have room for the original cap.
-/
noncomputable section
open Set Filter Function Metric MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger
open Tubes (Section)
open MarkedRound (Sizes)

def plate : Meridian := ⟨id,fun _ => 0⟩

theorem plate_profile {a T : ℝ} (h : a ∈ Ioo 0 T) : Profile plate a T := by
  refine ⟨⟨fun _ _ => contDiffAt_id,fun _ _ => contDiffAt_const,?_⟩,
    h.1,h.2,rfl,⟨fun _ => 0,contDiffAt_const,fun _ _ => ⟨rfl,rfl⟩⟩,
    fun _ h' => h',Eventually.of_forall (fun _ => ⟨rfl,rfl⟩)⟩
  intro t _
  simp [plate,Forward]

def height (a d s : ℝ) := mix s a (-d)

def lower (a w j d s : ℝ) := blend s (cap a w j d) plate

variable {K : Shape} {a w j d r T s : ℝ} {p : P}

theorem lower_profile (h : Sizes a w j (d+a) T) (hs : s ∈ I) :
    Profile (lower a w j d s) (a/4) T :=
  h.round.profile.blend (plate_profile ⟨h.round.profile.inner,h.round.profile.outer⟩) hs

theorem lower_rim (h : Sizes a w j (d+a) T) (s : ℝ) (ht : j+2*w ≤ r) :
    (lower a w j d s).R r = r ∧ (lower a w j d s).w r = d+height a d s := by
  have hh : (cap a w j d).R r = r ∧ (cap a w j d).w r = d+a := h.flat ht
  simp only [lower,blend,plate,hh.1,hh.2,id_eq,mix_self]
  refine ⟨trivial,?_⟩; unfold height mix;ring

def retract (a w j d : ℝ) : Film := fun t =>
  surface (lower a w j d (Real.smoothTransition t)) (height a d (Real.smoothTransition t))

theorem retract_flat (h : Sizes a w j (d+a) T) (t : ℝ) (hp : j+2*w ≤ ‖p‖) :
    retract a w j d t p = (d,p) := by
  let s := Real.smoothTransition t
  obtain ⟨h₁,h₂⟩ := lower_rim h s hp
  have he : (revolve (lower a w j d s) p).1 = p := radial_identity h₁
  exact Prod.ext ((congrArg (fun x => x-height a d s) h₂).trans (add_sub_cancel_right _ _)) he

theorem retract_start (a w j d : ℝ) : retract a w j d 0 = capsule a w j d := by
  simp [retract,height,lower,blend,mix,capsule]

theorem retract_stop (a w j d : ℝ) : retract a w j d 1 = fun p => (d,p) := by
  funext p
  have h : (revolve plate p).1 = p := radial_identity (m:=plate) rfl
  have he : lower a w j d 1 = plate := by simp [lower,blend,plate,mix];rfl
  simp only [retract,Real.smoothTransition.one,he,surface,h]
  simp [revolve,plate,height,mix]

theorem retract_smooth (h : Sizes a w j (d+a) T) (t : ℝ) (hp : ‖p‖ ≤ T) :
    ContDiffAt ℝ ∞ (uncurry (retract a w j d)) (t,p) := by
  have hc := h.round.profile
  have he := plate_profile ⟨hc.inner,hc.outer⟩
  have hm := movie_smooth hc he hp (Real.smoothTransition t)
  have ht : ContDiff ℝ ∞ (fun z : ℝ × P => (Real.smoothTransition z.1,z.2)) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hr := hm.comp (t,p) (f:=fun z => (Real.smoothTransition z.1,z.2)) ht.contDiffAt
  have hh : ContDiff ℝ ∞ (fun z : ℝ × P => height a d (Real.smoothTransition z.1)) := by
    have hg : ContDiff ℝ ∞ (fun z : ℝ × P => Real.smoothTransition z.1) := Real.smoothTransition.contDiff.comp (contDiff_fst (F:=P) (E:=ℝ))
    exact ((contDiff_const.sub hg).mul contDiff_const).add (hg.mul contDiff_const)
  exact (hr.snd.sub hh.contDiffAt).prodMk hr.fst

end SphereQ.Finger
end
