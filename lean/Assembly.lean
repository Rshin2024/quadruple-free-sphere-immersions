import Frame
import Fusion
import Round

/-!
# Four labeled sheets, one disk per label

The first three disks follow a stationary plane, graph and rounding.
The fourth follows the plane detour, the radial bend, then the shortened
stem. We use one exterior rim (radius L) for its moving subdisk. All its
parameters and normal sections below are concrete. In particular no
assumption of injectivity or exclusion is made about any inserted disk.

This is a local calculation in the straightened chart, not a
formalization of the ambient or global equivalence of insertions.
-/

noncomputable section
namespace ChartMovie
open Set Metric Filter MarkedBend MarkedDisks MarkedProfile
open MarkedBendBridge.Shorten
open scoped ContDiff Topology RealInnerProductSpace

abbrev E := Step.Space
abbrev signOK (a : Fin 3 → ℝ) := ∀ i, a i = -1 ∨ a i = 1
abbrev widthOK (L η : ℝ) := η ∈ Ioc 0 (L/1000000)

variable {a : Fin 3 → ℝ} {L η r t s α : ℝ} {p : Plane}

abbrev bell := MarkedRound.fourth
abbrev flat (L : ℝ) := graph standardCut (L/2) 0

def starting (L η α : ℝ) := blend α (flat L) (bell L η)

def zPole (L α : ℝ) := mix α (20*L) (L/10000)

def ray (a : Fin 3 → ℝ) (L r : ℝ) (z : Plane × ℝ) : E :=
  improved a L r z.2 + MarkedFrame.frame a L r z.2 z.1

def shifted (L s α : ℝ) (z : Plane × ℝ) : Plane × ℝ :=
  (z.1, move L s (z.2 - zPole L α))

def cap (a : Fin 3 → ℝ) (L η α r s : ℝ) (p : Plane) : E :=
  ray a L r (shifted L s α (revolve (starting L η α) p))

def surface (a : Fin 3 → ℝ) (L η α r s : ℝ) (p : FourDisk.Patch L) : FixedFoot.Point :=
  FourDisk.coords (cap a L η α r s p.val)

def actual (ha : signOK a) (L r : ℝ) : FourDisk.FrameAt a L r :=
  ⟨MarkedFrame.frame a L r, MarkedFrame.frame_normal ha L r⟩

theorem bell_ok (hL : 0 < L) (he : widthOK L η) :
    FourDisk.EndData L η (L/2) (bell L η) := by
  obtain ⟨h,k,j⟩ := MarkedRound.fourth_verified hL he
  exact ⟨hL,he.2,h,j,k⟩

theorem flat_ok (hL : 0 < L) : Profile (flat L) (L / 10000 / 4) L :=
  graph_profile standardCut_valid (by linarith) (by linarith) (by linarith) le_rfl

theorem starting_ok (hL : 0 < L) (he : widthOK L η) (ht : α ∈ Icc 0 1) :
    Profile (starting L η α) (L/10000/4) L :=
  (flat_ok hL).blend (bell_ok hL he).round.profile ht

@[simp] theorem last_meridian (L η : ℝ) : starting L η 1 = bell L η := by
  simp [starting, blend, mix]

theorem cap_eq (ha : signOK a) (L η r s : ℝ) :
    cap a L η 1 r s = FourDisk.mapDisk (actual ha L r) (move L s) (bell L η) := by
  funext p
  simp only [cap, last_meridian, shifted, zPole, mix, sub_self, zero_mul,
    one_mul, zero_add]
  rfl

def flatChart (a : Fin 3 → ℝ) (z : Plane × ℝ) : E :=
  z.2 • MarkedFrame.ν a 0 + MarkedFrame.straight a 0 z.1

theorem flatChart_injective (ha : signOK a) :
    Function.Injective (flatChart a) := by
  intro x y he
  have hz := congrArg (fun v => ⟪v,MarkedFrame.ν a 0⟫) he
  have step (u : Plane) :
      ⟪MarkedFrame.straight a 0 u, MarkedFrame.ν a 0⟫ = 0 :=
    MarkedFrame.straight_normal ha 0 u
  have h : x.2 = y.2 := by
    simpa only [flatChart, inner_add_left,step,real_inner_smul_left,
      real_inner_self_eq_norm_sq,MarkedFrame.unit ha,one_pow,mul_one,add_zero] using hz
  unfold flatChart at he
  rw [h] at he
  exact Prod.ext ((MarkedFrame.straight a 0).injective (add_left_cancel he)) h

theorem flatChart_zero (a : Fin 3 → ℝ) : flatChart a 0 = 0 := by
  simp [flatChart]

theorem flat_ray (ha : signOK a) (L : ℝ) (z : Plane × ℝ) :
    ray a L 0 z = flatChart a z := MarkedFrame.initial_fixed ha L z.2 z.1

@[simp] theorem plain (L α : ℝ) (z : Plane × ℝ) :
    shifted L 0 α z = (z.1,z.2-zPole L α) := by
  simp [shifted,move_zero]

theorem bypass_inj (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : α ∈ Icc 0 1) : Function.Injective (surface a L η α 0 0) := by
  intro x y h
  have hi := FourDisk.coords_injective h
  change cap a L η α 0 0 x.val = cap a L η α 0 0 y.val at hi
  rw [cap, cap, flat_ray ha, flat_ray ha, plain, plain] at hi
  obtain ⟨h1,h2⟩ := Prod.mk.inj (flatChart_injective ha hi)
  exact Subtype.ext ((starting_ok hL he ht).disk_injective x.property y.property
    (Prod.ext h1 (sub_left_inj.mp h2)))

theorem bypass_zero (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : α ∈ Icc 0 1) (hp : ‖p‖ ≤ L) : cap a L η α 0 0 p ≠ 0 := by
  let m := starting L η α
  have hm : Profile m (L/10000/4) L := starting_ok hL he ht
  intro h
  rw [cap,flat_ray ha,plain] at h
  have eq : ((revolve m p).1, (revolve m p).2-zPole L α) = 0 :=
    flatChart_injective ha (h.trans (flatChart_zero a).symm)
  have hx := congrArg Prod.fst eq
  have hp0 : p = 0 := by
    by_contra hne
    have hr := hm.radius_pos ⟨norm_pos_iff.mpr hne,hp⟩
    have hh : (revolve m p).1 = 0 := hx
    have hi := hm.image_radius hp
    rw [hh,norm_zero] at hi
    exact hr.ne hi
  have hz : m.w ‖p‖ - zPole L α = 0 := congrArg Prod.snd eq
  rw [hp0,norm_zero,hm.pole] at hz
  have hpos : 0 < zPole L α := mix_pos ht (by positivity) (by positivity)
  linarith

theorem bypass (D : Family L) (ha : signOK a) (he : widthOK L η)
    (ht : α ∈ Icc 0 1) (pts : Fin 4 → Source (FourDisk.Patch L))
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, D.union 0 0 (surface a L η α 0 0) (pts i) = X := by
  intro h
  have h0 := moving (left_mem_Icc.mpr D.positive.le)
  obtain ⟨⟨p,hp⟩,hi⟩ := FourDisk.four_imp D h0 (bypass_inj ha D.positive he ht) pts hd X h
  rw [← hp] at hi
  exact bypass_zero ha D.positive he ht (mem_closedBall_zero_iff.mp p.property)
    (FourDisk.at_zero D 0 h0 (X:=cap a L η α 0 0 p.val) rfl hi)

theorem bend (D : Family L) (ha : signOK a) (he : widthOK L η)
    (hr : r ∈ Icc 0 1) (pts : Fin 4 → Source (FourDisk.Patch L))
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, D.union 0 0 (surface a L η 1 r 0) (pts i) = X := by
  have eq : surface a L η 1 r 0 = FourDisk.fourth (actual ha L r) id (bell L η) := by
    funext x
    rw [surface,cap_eq ha]
    rw [show move L 0 = id from funext (move_zero L)]
    rfl
  rw [eq]
  exact FourDisk.bending _ D ha hr (bell_ok D.positive he) pts hd X

theorem extract (D : Family L) (ha : signOK a) (he : widthOK L η)
    (ht : Active L s t) (pts : Fin 4 → Source (FourDisk.Patch L))
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, D.union s t (surface a L η 1 1 s) (pts i) = X := by
  have eq : surface a L η 1 1 s =
      FourDisk.fourth (actual ha L 1) (move L s) (bell L η) := by
    funext x
    rw [surface,cap_eq ha]
    rfl
  rw [eq]
  exact FourDisk.pulling _ D ha ht (bell_ok D.positive he)
    (FourDisk.concrete_slide D.positive ht.height) pts hd X

/-- Interfaces of the four explicitly timed stages: before -2 plane;
-2 to -1 bypass; -1 to 0 bending; 0 to 1 growth; 1 to 2 rounding. -/
def bypassTime (t : ℝ) := Real.smoothTransition (t+2)
def bendTime (t : ℝ) := Real.smoothTransition (t+1)

lemma unit_step (t : ℝ) : Real.smoothTransition t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def fourthStage (a : Fin 3 → ℝ) (L η t : ℝ) :=
  cap a L η (bypassTime t) (bendTime t) (rise L t)

def world (D : Family L) (a : Fin 3 → ℝ) (η t : ℝ) :=
  D.union (rise L t) (turn t) (surface a L η (bypassTime t) (bendTime t) (rise L t))

theorem world_ok (D : Family L) (ha : signOK a) (he : widthOK L η)
    (t : ℝ) (pts : Fin 4 → Source (FourDisk.Patch L))
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, world D a η t (pts i) = X := by
  have h := clock_active D.positive t
  unfold world
  rcases le_or_gt t (-1) with h₁|h₁
  · rw [show rise L t = 0 by simp [rise,Real.smoothTransition.zero_of_nonpos
        (by linarith : t ≤ 0)],
        show turn t = 0 by exact Real.smoothTransition.zero_of_nonpos (by linarith),
        show bendTime t = 0 by exact Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact bypass D ha he (unit_step _) pts hd X
  rw [show bypassTime t = 1 by exact Real.smoothTransition.one_of_one_le (by linarith)]
  rcases le_or_gt t 0 with h₂|h₂
  · rw [show rise L t = 0 by simp [rise,Real.smoothTransition.zero_of_nonpos h₂],
        show turn t = 0 by exact Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact bend D ha he (unit_step _) pts hd X
  rw [show bendTime t = 1 by exact Real.smoothTransition.one_of_one_le (by linarith)]
  exact extract D ha he h pts hd X

def width (η : ℝ) : Fin 3 → ℝ := fun _ => η

lemma fine (he : widthOK L η) (i : Fin 3) :
    width η i ∈ Ioc 0 (L/10000) := by
  exact ⟨he.1, by unfold width;linarith [he.1,he.2]⟩

/-- A concrete local deformation. The retained sheets include the full
unchanged exteriors of their active disks. The fourth sheet is taken up to
its prescribed moving rim of radius L, cf. the separate collar check. -/
def deformation (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ) :=
  world (MarkedRound.family hL (fine he)) a η t

/-- No unverified geometric hypotheses on the maps, no sampled times and
no postulated embedding or separation of individual disks. -/
theorem no_quadruple (hL : 0 < L) (he : widthOK L η) (ha : signOK a)
    (t : ℝ) (pts : Fin 4 → Source (FourDisk.Patch L))
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, deformation hL he a t (pts i) = X :=
  world_ok (MarkedRound.family hL (fine he)) ha he t pts hd X

end ChartMovie
end
#print axioms ChartMovie.no_quadruple
