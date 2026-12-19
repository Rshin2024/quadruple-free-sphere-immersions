import MountTurn

/-!
# One smooth disk, including a full retraction

The meridian is fixed in source coordinates. It has unit tip radius,
a thin shaft and an exactly flat outer collar. Varying the sphere radius
uses the ambient chart from MountCoordinates. A second parameter shrinks
the whole disk to the original wall when the sphere is small.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks MarkedProfile
open WallSwitch (Chart vec wall radialSq)
open TestSpheres (Pt orientation)
open scoped ContDiff

def width : ℝ := 1/10000
def shell := MarkedRound.model 1 width 3 10
def flat : Meridian := ⟨id,fun _ => 0⟩
def rod (s : ℝ) := blend s flat shell

theorem sizes : MarkedRound.Sizes 1 width 3 10 4 := by constructor <;> norm_num [width]
theorem flat_profile : Profile flat (1/4) 4 := by
  refine ⟨⟨fun _ _ => contDiffAt_id,fun _ _ => contDiffAt_const,?_⟩,by norm_num,
    by norm_num,rfl,⟨fun _ => 0,contDiffAt_const,fun _ _ => ⟨rfl,rfl⟩⟩,
    fun _ ht => ht,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩
  intro t _
  simp [flat,Forward]

theorem shell_profile : Profile shell (1/4) 4 := sizes.round.profile
theorem shell_rim : shell.w 4 = 10 := (MarkedRound.verified sizes).2.1
theorem shell_flat {t : ℝ} (h : 7/2 ≤ t) : shell.R t = t ∧ shell.w t = 10 :=
  sizes.flat (by unfold width; linarith)

variable {s R : ℝ} {p : Plane}

theorem rod_profile (hs : s ∈ Icc (0:ℝ) 1) : Profile (rod s) (1/4) 4 :=
  flat_profile.blend shell_profile hs

theorem rod_rim (s : ℝ) : (rod s).w 4 = 10*s := by
  simp only [rod,blend,flat,shell_rim,mix]
  ring

theorem rod_flat (s : ℝ) (hp : 7/2 ≤ ‖p‖) : revolve (rod s) p = (p,10*s) := by
  obtain ⟨ha,hb⟩ := shell_flat hp
  have he : (rod s).R ‖p‖ = ‖p‖ := by simp [rod,blend,flat,ha]
  apply Prod.ext
  · exact radial_identity (p := p) he
  change mix s 0 (shell.w ‖p‖) = 10*s
  rw [hb]
  unfold mix
  ring

theorem rod_zero (p : Plane) : revolve (rod 0) p = (p,0) := by
  rw [rod,revolve_blend,sub_zero,one_smul,zero_smul,add_zero]
  exact Prod.ext (radial_identity rfl) rfl

theorem rod_one (p : Plane) : revolve (rod 1) p = revolve shell p := by
  rw [rod,revolve_blend,sub_self,zero_smul,one_smul,zero_add]

theorem rod_height (hs : s ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ 4) :
    10*s - (revolve (rod s) p).2 ∈ Icc (0:ℝ) 10 := by
  have h := rod_profile hs
  have he := h.monotone (show ‖p‖ ∈ Icc (0:ℝ) 4 from ⟨norm_nonneg _,hp⟩)
    (show (4:ℝ) ∈ Icc (0:ℝ) 4 by norm_num) hp
  rw [rod_rim] at he
  exact ⟨sub_nonneg.mpr he, by
    change 10*s - (rod s).w ‖p‖ ≤ 10
    linarith [hs.2,h.depth_nonneg ⟨norm_nonneg p,hp⟩]⟩

theorem rod_width (hs : s ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ 4) :
    ‖(revolve (rod s) p).1‖ ≤ 4 := by
  have h := rod_profile hs
  rw [h.image_radius hp]
  rcases (norm_nonneg p).eq_or_lt with hx|hx
  · rw [← hx,h.radius_zero]; norm_num
  rcases hp.eq_or_lt with hu|hu
  · rw [hu]
    exact (h.collar.self_of_nhds.1).le
  exact (h.bounds _ ⟨hx,hu⟩).2.le

def raw (b : Bool) (s : ℝ) (p : Plane) := seat b s (revolve (rod s) p)
def arm (i : Fin 5) (b : Bool) (R s : ℝ) (p : Plane) :=
  shift i (turn b (warp i R (raw b s p)))

theorem raw_control (b : Bool) (hs : s ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ 4) :
    (raw b s p).1 ∈ Icc (0:ℝ) 10 ∧ |(raw b s p).2.1| ≤ 4 ∧ |(raw b s p).2.2| ≤ 4 := by
  have h := WallSwitch.abs_plane (revolve (rod s) p).1
  have hw := rod_width hs hp
  exact ⟨rod_height hs hp,by
    change |orientation b * (revolve (rod s) p).1 0| ≤ 4
    rw [(orient b).abs]
    exact h.1.trans hw,h.2.trans hw⟩

theorem arm_injective (i : Fin 5) (b : Bool) (hR : rangeR R) (hs : s ∈ Icc (0:ℝ) 1) :
    InjOn (arm i b R s) (closedBall (0:Plane) 4) := by
  have h := (shift_chart i).comp ((turn_chart b).comp
    ((warp_chart hR i).comp (seat_chart b s)))
  exact fun _ hp _ hq he => (rod_profile hs).disk_injective hp hq (h.inj he)

theorem arm_rank (i : Fin 5) (b : Bool) (hR : rangeR R) (hs : s ∈ Icc (0:ℝ) 1)
    (hp : ‖p‖ ≤ 4) : Function.Injective (fderiv ℝ (arm i b R s) p) := by
  have h := (shift_chart i).comp ((turn_chart b).comp
    ((warp_chart hR i).comp (seat_chart b s)))
  exact WallSwitch.rank_comp (f := revolve (rod s))
    (g := shift i ∘ turn b ∘ warp i R ∘ seat b s) ((rod_profile hs).smooth hp) h.smooth.contDiffAt
    ((rod_profile hs).full_rank hp) (h.rank _)

theorem arm_joint (i : Fin 5) (b : Bool) (R s : ℝ) (hp : ‖p‖ ≤ 4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Plane => arm i b z.1 z.2.1 z.2.2) (R,s,p) := by
  have hm : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Plane => revolve (rod z.2.1) z.2.2) (R,s,p) :=
    (movie_smooth flat_profile shell_profile hp s).comp (R,s,p) (f := Prod.snd) contDiffAt_snd
  have hraw : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Plane => raw b z.2.1 z.2.2) (R,s,p) :=
    (seat_smooth b).contDiffAt.comp (R,s,p)
      (f := fun z : ℝ × ℝ × Plane => (z.2.1,revolve (rod z.2.1) z.2.2)) (contDiffAt_snd.fst.prodMk hm)
  have hw := (warp_smooth i).contDiffAt.comp (R,s,p)
    (f := fun z : ℝ × ℝ × Plane => (z.1,raw b z.2.1 z.2.2)) (contDiffAt_fst.prodMk hraw)
  exact ((shift_chart i).comp (turn_chart b)).smooth.contDiffAt.comp _ hw

theorem arm_edge (i : Fin 5) (b : Bool) (R s : ℝ) (hp : ‖p‖ ≤ 4)
    (he : revolve (rod s) p = (p,10*s)) :
    arm i b R s p = wall (base i + (1/100:ℝ) • p) := by
  have hz : raw b s p = (0,orientation b*p 0,p 1) := by simp [raw,seat,he]
  let Z : Pt := (0,(1/100) * (orientation b*p 0),(1/100)*p 1)
  have hw : warp i R (raw b s p) = Z := by
    rw [hz]
    simp [warp,lift,expand,height,gain,gate_before (by norm_num : (0:ℝ) ≤ 2),Z]
  have hq : radialSq Z ≤ (1/10:ℝ)^2 := by
    have ha := (WallSwitch.abs_plane p).1.trans hp
    have hb : |orientation b * p 0| ≤ 4 := by rw [(orient b).abs]; exact ha
    have hc := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).mpr hb
    rw [sq_abs] at hc
    dsimp [Z,radialSq]
    linarith
  rw [arm,hw,turn_inner b hq,shift,map_add,map_smul]
  congr 1
  change (orientation b * 0,orientation b * ((1/100) * (orientation b*p 0)),
    (1/100)*p 1) = ((1/100:ℝ) • (0,p 0,p 1) : Pt)
  simp only [Prod.smul_mk,smul_eq_mul,mul_zero]
  rw [mul_left_comm (orientation b), (orient b).mul]

theorem arm_flat (i : Fin 5) (b : Bool) (R s : ℝ) (hp : ‖p‖ ≤ 4) (hl : 7/2 ≤ ‖p‖) :
    arm i b R s p = wall (base i + (1/100:ℝ) • p) :=
  arm_edge i b R s hp (rod_flat s hl)

theorem arm_zero (i : Fin 5) (b : Bool) (R : ℝ) (hp : ‖p‖ ≤ 4) :
    arm i b R 0 p = wall (base i + (1/100:ℝ) • p) :=
  arm_edge i b R 0 hp (by rw [rod_zero,mul_zero])

end Mount
