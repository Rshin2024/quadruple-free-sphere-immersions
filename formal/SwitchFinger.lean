import SwitchBounds

/-!
# Three round disks complete with their flares and flat collars

The pole is at axial depth zero. The bubble is shifted by one radius to
make its center, instead of its pole, coincide with the moving triple.
Each disk comes from the explicit smooth meridian of MarkedRound.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open MarkedRound (model Sizes)
open ChartMovie (widthOK)

variable {L η k s : ℝ} {p : Plane} {i : Fin 3}

def rim (L : ℝ) := 2*(L/10)
def rad (L : ℝ) (i : Fin 3) := if i = 2 then L/10000 else L/100
def offset (L : ℝ) (i : Fin 3) := if i = 2 then L/10000 else 0
def slope (L : ℝ) (i : Fin 3) (s : ℝ) := if i = 2 then s/L else 0

theorem slope_smooth (L : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (slope L i) := by
  unfold slope
  by_cases hi : i = 2
  · simp only [if_pos hi]
    exact contDiff_id.div_const _
  · simp only [if_neg hi]
    exact contDiff_const

theorem slope_bound (hL : 0 < L) (hs : |s| ≤ L) (i : Fin 3) : |slope L i s| ≤ 1 := by
  unfold slope
  split
  · rw [abs_div, abs_of_pos hL, div_le_one hL]
    exact hs
  · simp

def shell (L η : ℝ) (i : Fin 3) : Meridian :=
  model (rad L i) η (L/10) (7*L + offset L i)

theorem sizes (hL : 0 < L) (he : widthOK L η) (i : Fin 3) :
    Sizes (rad L i) η (L/10) (7*L + offset L i) (rim L) := by
  unfold rad offset rim
  split <;> constructor <;> linarith [he.1,he.2]

theorem profile (hL : 0 < L) (he : widthOK L η) (i : Fin 3) :
    Profile (shell L η i) (rad L i / 4) (rim L) :=
  (sizes hL he i).round.profile

theorem rim_pos (hL : 0 < L) : 0 < rim L := by unfold rim; linarith

def seat (k d : ℝ) (Q : Plane × ℝ) : Pt := (k*Q.1 0,Q.2-d,Q.1 1)

def unseat (k d : ℝ) (Z : Pt) : Plane × ℝ :=
  (vec (k*Z.1,Z.2.2),Z.2.1+d)

theorem seat_chart (hk : Sign k) (d : ℝ) : Chart (seat k d) := by
  refine Chart.of_inverse (r := unseat k d) ?_ ?_ ?_
  · exact (contDiff_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst)).prodMk
      ((contDiff_snd.sub contDiff_const).prodMk ((EuclideanSpace.proj (𝕜:=ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst))
  · exact (vec.contDiff.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd.snd)).prodMk
      (contDiff_snd.fst.add contDiff_const)
  · intro Z
    simp [unseat, seat, hk.mul]

def straight (L η k : ℝ) (i : Fin 3) (p : Plane) : Pt :=
  seat k (offset L i) (revolve (shell L η i) p)

def travel (L k : ℝ) (i : Fin 3) (s : ℝ) (Z : Pt) : Pt :=
  place i (route L k s (slope L i s) Z)

def finger (L η k : ℝ) (i : Fin 3) (s : ℝ) (p : Plane) : Pt :=
  travel L k i s (straight L η k i p)

theorem travel_chart (k L s : ℝ) (i : Fin 3) : Chart (travel L k i s) :=
  (place_chart i).comp (route_chart L k s (slope L i s))

theorem travel_smooth (L k : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : ℝ × Pt => travel L k i z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Pt => (z.1,slope L i z.1,z.2)) :=
    contDiff_fst.prodMk (((slope_smooth L i).comp contDiff_fst).prodMk contDiff_snd)
  have h' := (route_smooth L k).comp h
  exact (place_chart i).smooth.comp h'

theorem finger_smooth (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (s : ℝ) (hp : ‖p‖ ≤ rim L) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => finger L η k i z.1 z.2) (s,p) := by
  have hc := (seat_chart hk (offset L i)).smooth.contDiffAt.comp p
    ((profile hL he i).smooth hp)
  have ht : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => (z.1,straight L η k i z.2)) (s,p) :=
    contDiffAt_fst.prodMk (hc.comp (f:=Prod.snd) (s,p) contDiffAt_snd)
  have hf := (travel_smooth L k i).contDiffAt.comp (s,p) ht
  exact hf

theorem finger_slice (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (s : ℝ) (hp : ‖p‖ ≤ rim L) : ContDiffAt ℝ ∞ (finger L η k i s) p :=
  (finger_smooth hL he hk i s hp).comp (f:=fun x => (s,x)) p
    (contDiffAt_const.prodMk contDiffAt_id)

theorem finger_injective (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (s : ℝ) :
    InjOn (finger L η k i s) (closedBall 0 (rim L)) := by
  intro p hp q hq h
  exact (profile hL he i).disk_injective hp hq
    ((seat_chart hk (offset L i)).inj ((travel_chart k L s i).inj h))

theorem finger_rank (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (s : ℝ) (hp : ‖p‖ ≤ rim L) :
    Function.Injective (fderiv ℝ (finger L η k i s) p) := by
  have h := (travel_chart k L s i).comp (seat_chart hk (offset L i))
  have hR := rank_comp ((profile hL he i).smooth hp) h.smooth.contDiffAt
    ((profile hL he i).full_rank hp) (h.rank _)
  exact hR

theorem shell_end (hL : 0 < L) (he : widthOK L η) (i : Fin 3) :
    (shell L η i).w (rim L) = 7*L + offset L i :=
  ((sizes hL he i).flat (sizes hL he i).rim.le).2

theorem straight_axial (hL : 0 < L) (he : widthOK L η) (k : ℝ) (i : Fin 3)
    (hp : ‖p‖ ≤ rim L) :
    (straight L η k i p).2.1 ∈ Icc (-(offset L i)) (7*L) := by
  have hm := profile hL he i
  have h0 := hm.depth_nonneg ⟨norm_nonneg _,hp⟩
  have h1 := hm.monotone ⟨norm_nonneg _,hp⟩ ⟨(rim_pos hL).le,le_rfl⟩ hp
  rw [shell_end hL he] at h1
  change (shell L η i).w ‖p‖ - offset L i ∈ _
  constructor <;> linarith

theorem straight_radial (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (i : Fin 3)
    (hp : ‖p‖ ≤ rim L) :
    let Z := straight L η k i p
    Z.1^2 + Z.2.2^2 = ((shell L η i).R ‖p‖)^2 := by
  have hr := congrArg (fun x : ℝ => x^2) ((profile hL he i).image_radius hp)
  rw [plane_norm] at hr
  dsimp only [straight,seat]
  rw [mul_pow, hk.sq, one_mul, hr]

theorem straight_bounds (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (i : Fin 3)
    (hp : ‖p‖ ≤ rim L) :
    let Z := straight L η k i p
    |Z.1| ≤ L/5 ∧ Z.2.1 ∈ Icc (-L) (7*L) ∧ |Z.2.2| ≤ L/5 := by
  have hm := profile hL he i
  have hr : ‖(revolve (shell L η i) p).1‖ ≤ L/5 := by
    rw [hm.image_radius hp]
    rcases (norm_nonneg p).eq_or_lt with h|h
    · rw [← h, hm.radius_zero]; linarith
    rcases hp.eq_or_lt with r|r
    · rw [r,hm.collar.self_of_nhds.1]; unfold rim; linarith
    exact (hm.bounds _ ⟨h,r⟩).2.le.trans (by unfold rim; linarith)
  obtain ⟨h₁,h₂⟩ := abs_plane (revolve (shell L η i) p).1
  have ha := straight_axial hL he k i hp
  have hb : offset L i ≤ L := by unfold offset; split <;> linarith
  exact ⟨(hk.abs _).trans_le (h₁.trans hr), ⟨(neg_le_neg hb).trans ha.1,ha.2⟩, h₂.trans hr⟩

theorem finger_collar (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (i : Fin 3)
    (s : ℝ) (hp : ‖p‖ ≤ rim L) (hc : 3*L/20 ≤ ‖p‖) :
    finger L η k i s p = wall (site L i p) := by
  have hm := sizes hL he i
  obtain ⟨hr,hw⟩ := hm.flat (t:=‖p‖) (by linarith [he.2])
  have hx : straight L η k i p = (k*p 0,7*L,p 1) := by
    have hR : (revolve (shell L η i) p).1 = p := radial_identity hr
    have hW : (revolve (shell L η i) p).2 = 7*L + offset L i := hw
    simp only [straight,seat,hR,hW,add_sub_cancel_right]
  have hu : |k*p 0| ≤ L/5 := by
    rw [hk.abs]
    exact (abs_plane p).1.trans (hp.trans (by unfold rim; linarith))
  rw [finger,hx,travel,route_last hL hk hu ⟨by linarith,le_rfl⟩,hk.mul,sub_self,mul_zero,
    site_wall]

theorem finger_bound (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hp : ‖p‖ ≤ rim L) :
    distSq 0 (finger L η k i s p) < (12*L)^2 := by
  let Z := straight L η k i p
  let X := route L k s (slope L i s) Z
  obtain ⟨hu,hq,hv⟩ := straight_bounds hL he hk i hp
  obtain ⟨hx,hy⟩ := route_bound hL hk hs hu hq (slope L i s) Z.2.2
  change distSq 0 (place i X) < _
  rw [placed_sq,distSq,sub_zero]
  have h1 : X.1^2 ≤ (8*L)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h2 : X.2.1^2 ≤ (8*L)^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have h3 : X.2.2^2 ≤ (L/5)^2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  nlinarith only [h1,h2,h3,sq_pos_of_pos hL]

end WallSwitch
end
