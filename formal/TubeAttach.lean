import TubeWidths

/-!
# The attachment function on a fixed source sphere

This file defines the map without any proof arguments. It is therefore
usable for endpoint identifications independent of the way in which the
tube geometry, source disks and width bound were exhibited.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


abbrev Placement := J → P → S
abbrev TubesAt := J → Section → Y

def meridian (L : ℝ) (stop join : J → ℝ) (W : Width) (i : J) : Meridian :=
  MarkedRound.model (rad L i) (W i) (join i) (stop i + shift L i)

def parameters (L : ℝ) (stop join : J → ℝ) (W : Width) (i : J) (p : P) : Section :=
  let R := revolve (meridian L stop join W i) p
  (R.2 - shift L i,R.1)

def disk (B : TubesAt) (L : ℝ) (stop join : J → ℝ) (W : Width) (i : J) (p : P) : Y :=
  B i (parameters L stop join W i p)

def AtFoot (a : Placement) (rim : J → ℝ) (x : S) (z : J × P) : Prop :=
  ‖z.2‖ < rim z.1 ∧ a z.1 z.2 = x

def coding (a : Placement) (rim : J → ℝ) (x : S) : Option (J × P) := by
  classical
  exact if h : ∃ z, AtFoot a rim x z then some h.choose else none

def attach (f : Map) (a : Placement) (B : TubesAt) (L : ℝ) (stop join rim : J → ℝ)
    (W : Width) : Map := fun x =>
  match coding a rim x with
  | none => f x
  | some (i,p) => disk B L stop join W i p

variable {L η t : ℝ} {F : Movie} {u : U} {x : S} {p : P} {i : J} {W : Width}

namespace Data
variable (D : Data F u L)

def feet (t : ℝ) : Placement := fun i => D.foot i t
def solids (t : ℝ) : TubesAt := fun i => D.tube i t
def walk (t a : ℝ) (W : Width) :=
  attach (F t) (D.feet t) (D.solids t) a D.stop D.join D.rim W
def tag (t : ℝ) := coding (D.feet t) D.rim
def arm (t a : ℝ) (W : Width) := disk (D.solids t) a D.stop D.join W

theorem some_tag {z : J × P} (h : D.tag t x = some z) :
    ‖z.2‖ < D.rim z.1 ∧ D.foot z.1 t z.2 = x := by
  unfold tag coding at h
  split at h
  · rename_i h'
    obtain rfl := Option.some.inj h
    exact h'.choose_spec
  contradiction

theorem tag_iff (ht : t ∈ Icc (0:ℝ) 1) :
    D.tag t x = some (i,p) ↔ ‖p‖ < D.rim i ∧ D.foot i t p = x := by
  refine ⟨D.some_tag,?_⟩
  rintro ⟨hp,rfl⟩
  have h : ∃ z, AtFoot (D.feet t) D.rim (D.foot i t p) z := ⟨(i,p),hp,rfl⟩
  have he := D.foot_sep t ht h.choose.1 h.choose.2 i p h.choose_spec.1.le hp.le h.choose_spec.2
  rw [tag,coding,dif_pos h]
  exact congrArg some (Prod.ext he.1 he.2)

theorem none_tag (h : D.tag t x = none) (i : J) (p : P) (hp : ‖p‖ < D.rim i) :
    D.foot i t p ≠ x := by
  intro he
  have hf : ∃ z, AtFoot (D.feet t) D.rim x z := ⟨(i,p),hp,he⟩
  rw [tag,coding,dif_pos hf] at h
  contradiction

theorem outside (a : ℝ) (W : Width) (h : D.tag t x = none) : D.walk t a W x = F t x := by
  unfold tag at h
  rw [walk,attach,h]

theorem inside_disk (a : ℝ) (W : Width) (h : D.tag t x = some (i,p)) :
    D.walk t a W x = D.arm t a W i p := by
  unfold tag at h
  rw [walk,attach,h]
  rfl

theorem on_foot (a : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (W : Width) (hp : ‖p‖ < D.rim i) :
    D.walk t a W (D.foot i t p) = D.arm t a W i p :=
  D.inside_disk a W ((D.tag_iff ht).mpr ⟨hp,rfl⟩)

end Data

namespace Layout
variable (D : Layout L)

abbrev profile (W : Width) (i : J) := meridian L D.stop D.join W i
abbrev sec (W : Width) (i : J) := parameters L D.stop D.join W i

theorem valid (h : Fit D W) (i : J) :
    Profile (D.profile W i) (rad L i / 4) (D.rim i) := (h i).2.round.profile

theorem profile_end (h : Fit D W) (i : J) :
    (D.profile W i).w (D.rim i) = D.stop i + shift L i :=
  ((h i).2.flat (h i).2.rim.le).2

theorem flat (h : Fit D W) (hp : D.join i + 2*W i ≤ ‖p‖) :
    D.sec W i p = (D.stop i,p) := by
  have hR : (revolve (D.profile W i) p).1 = p := radial_identity ((h i).2.flat hp).1
  have hw : (revolve (D.profile W i) p).2 = D.stop i + shift L i := ((h i).2.flat hp).2
  exact Prod.ext (by change (revolve (D.profile W i) p).2 - _ = _;rw [hw,add_sub_cancel_right]) hR

theorem sec_smooth (h : Fit D W) (i : J) (hp : ‖p‖ ≤ D.rim i) :
    ContDiffAt ℝ ∞ (D.sec W i) p := by
  have hs := (D.valid h i).smooth hp
  exact (hs.snd.sub contDiffAt_const).prodMk hs.fst

theorem sec_rank (h : Fit D W) (i : J) (hp : ‖p‖ ≤ D.rim i) :
    Injective (fderiv ℝ (D.sec W i) p) := by
  let j : P × ℝ → Section := fun z => (z.2-shift L i,z.1)
  have hj : WallSwitch.Chart j :=
    WallSwitch.Chart.of_inverse (r:=fun z => (z.2,z.1+shift L i))
      ((contDiff_snd.sub contDiff_const).prodMk contDiff_fst)
      (contDiff_snd.prodMk (contDiff_fst.add contDiff_const))
      (fun z => Prod.ext rfl (sub_add_cancel _ _))
  have hs := D.valid h i
  have hr := WallSwitch.rank_comp (hs.smooth hp) hj.smooth.contDiffAt (hs.full_rank hp) (hj.rank _)
  exact hr

theorem sec_inject (h : Fit D W) {r : P} (hp : ‖p‖ ≤ D.rim i)
    (hr : ‖r‖ ≤ D.rim i) (he : D.sec W i p = D.sec W i r) : p = r := by
  exact (D.valid h i).disk_injective (mem_closedBall_zero_iff.mpr hp) (mem_closedBall_zero_iff.mpr hr)
    (Prod.ext (congrArg Prod.snd he) (sub_left_inj.mp (congrArg Prod.fst he)))

theorem sec_bounds (h : Fit D W) (hp : ‖p‖ ≤ D.rim i) :
    (D.sec W i p).1 ∈ Icc (-(shift L i)) (D.stop i) ∧
    ‖(D.sec W i p).2‖ = (D.profile W i).R ‖p‖ := by
  have hm := D.valid h i
  have hh := hm.monotone ⟨norm_nonneg _,hp⟩ ⟨(D.rim_pos i).le,le_rfl⟩ hp
  rw [D.profile_end h] at hh
  refine ⟨?_,hm.image_radius hp⟩
  change (D.profile W i).w ‖p‖ - shift L i ∈ _
  constructor <;> linarith [hm.depth_nonneg ⟨norm_nonneg _,hp⟩]

theorem sec_radius (h : Fit D W) (hp : ‖p‖ < D.rim i) :
    ‖(D.sec W i p).2‖ < D.rim i := by
  rw [(D.sec_bounds h hp.le).2]
  rcases (norm_nonneg p).eq_or_lt with he|he
  · rw [← he,(D.valid h i).radius_zero]; exact D.rim_pos _
  exact ((D.valid h i).bounds _ ⟨he,hp⟩).2

end Layout

theorem Data.collar (D : Data F u L) (h : Fit D.toLayout W)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ D.rim i)
    (ho : D.join i + 2*W i ≤ ‖p‖) : D.arm t L W i p = F t (D.foot i t p) := by
  change D.tube i t (D.toLayout.sec W i p) = _
  rw [D.toLayout.flat h ho,D.base t ht i p hp]

end SphereQ.Tubes
end
