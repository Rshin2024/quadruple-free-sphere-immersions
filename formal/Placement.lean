import RouteRelative
import SleeveData

/-!
# Scale-independent positions of the four fingers

The axis interval for each finger ends at its own positive station.
All positive stations, down to the deleted center, are tested. A port
may have either angular orientation. The longitudinal parameter and
the angular coordinate of the transverse disk are both retained.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Placement TubesAt Width FootGerm)
open Sleeves (Straight Euclidean Port)

abbrev I := Icc (0:ℝ) 1

def direction (i : J) : Y :=
  ![(-1,0,0),(0,-1,0),(0,0,-1),
    (1 / Real.sqrt 3,1 / Real.sqrt 3,1 / Real.sqrt 3)] i

theorem direction_unit (i : J) : normSq (direction i) = 1 := by
  fin_cases i <;> norm_num [normSq,direction,div_pow,Real.sq_sqrt]

def dot (x y : Y) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

theorem direction_dot (i : J) (x : Y) : dot (direction i) x = Tubes.projection i x := by
  fin_cases i <;> simp [direction,dot,Tubes.projection,MarkedTips.diagProj]; ring

theorem polarization (x y : Y) : normSq (x+y) = normSq x + 2*dot x y + normSq y := by
  simp only [normSq,dot,Prod.fst_add,Prod.snd_add]
  ring

theorem axial {i : J} {T : Port} (h : Euclidean (direction i) T) (z : Section) :
    Tubes.projection i (T z) = z.1 := by
  have he : T ((1,0)+z) = direction i + T z := by rw [map_add,h.axis,one_smul]
  have hh := congrArg normSq he
  rw [h.length,polarization,direction_dot,direction_unit,h.length] at hh
  simp only [Prod.fst_add,Prod.snd_add,zero_add] at hh
  linarith

structure Kit where
  foot : Placement
  tube : TubesAt
  room : WallSwitch.Ambient
  stop : Width
  rim : Width

def Kit.center (K : Kit) := K.room.toWorld 0
abbrev Stations (d : Width) := {z : J × ℝ // z.2 ∈ Ioc (0:ℝ) (d z.1)}
def Kit.axis (K : Kit) (z : Stations K.stop) := K.tube z.val.1 (z.val.2,0)
def Kit.apply (K : Kit) (f : Map) (j : Width) (a η : ℝ) :=
  Tubes.attach f K.foot K.tube a K.stop j K.rim (fun _ => η)

def Fits (K : Kit) (j : Width) : Prop :=
  ∀ i, 0 < j i ∧ j i < K.stop i ∧ j i < K.rim i

/-- The data used for one stationary insertion. The full foot is a
two-dimensional parameter disk on the source sphere. -/
structure Valid (u : U) (f : Map) (K : Kit) : Prop where
  stop_pos : ∀ i, 0 < K.stop i
  rim_pos : ∀ i, 0 < K.rim i
  smooth_foot : ∀ i, ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (K.foot i)
  regular_foot : ∀ i p, ‖p‖ < K.rim i → Injective (fderiv ℝ (f ∘ K.foot i) p)
  disjoint : ∀ i p j r, ‖p‖ ≤ K.rim i → ‖r‖ ≤ K.rim j →
    K.foot i p = K.foot j r → i = j ∧ p = r
  smooth : ∀ i, ContDiff ℝ ∞ (K.tube i)
  rank : ∀ i q, q ∈ Icc 0 (K.stop i) → Injective (fderiv ℝ (K.tube i) (q,0))
  base : ∀ i p, ‖p‖ ≤ K.rim i → K.tube i (K.stop i,p) = f (K.foot i p)
  straight : ∃ r > (0:ℝ), ∀ i, Straight K.room (direction i) r (K.tube i)
  center : K.center ∈ u
  clear : ∀ x, f x ≠ K.center
  away : ∀ z, K.axis z ≠ K.center
  inside : ∀ z, K.axis z ∈ u
  compatible : Routing.Compatible f K.axis

/-- Data for transport. The foot and the parametric charts are allowed
to vary. Longitudinal and source radii have been made common. -/
structure Sweep (u : U) (F : Movie) (K : ℝ → Kit) (d R : Width) : Prop where
  valid : ∀ t ∈ I, Valid u (F t) (K t)
  common : ∀ t ∈ I, (K t).stop = d ∧ (K t).rim = R
  foot : ∀ i, ContMDiff 𝓘(ℝ,ℝ × P) (𝓡 2) ∞
    (fun z : ℝ × P => (K z.1).foot i z.2)
  smooth : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Section => (K z.1).tube i z.2)
  world : ContDiff ℝ ∞ (fun z : ℝ × Y => (K z.1).room.toWorld z.2)
  local_map : ContDiff ℝ ∞ (fun z : ℝ × Y => (K z.1).room.toLocal z.2)
  collar : ∃ r > (0:ℝ), ∀ t ∈ I, ∀ i, Straight (K t).room (direction i) r ((K t).tube i)

variable {u : U} {f : Map} {K : Kit} {j : Width}

theorem Valid.stationary (h : Valid u f K) :
    Sweep u (fun _ => f) (fun _ => K) K.stop K.rim := by
  obtain ⟨r,hr,he⟩ := h.straight
  exact ⟨fun _ _ => h,fun _ _ => ⟨rfl,rfl⟩,
    fun i => (h.smooth_foot i).comp contDiff_snd.contMDiff,
    fun i => (h.smooth i).comp contDiff_snd,
    K.room.smooth.comp contDiff_snd,K.room.inverse_smooth.comp contDiff_snd,
    r,hr,fun _ _ => he⟩

theorem Valid.has_fit (h : Valid u f K) : ∃ j, Fits K j := by
  refine ⟨fun i => min (K.stop i) (K.rim i) / 2,fun i => ?_⟩
  have hp := lt_min (h.stop_pos i) (h.rim_pos i)
  exact ⟨half_pos hp,(half_lt_self hp).trans_le (min_le_left _ _),
    (half_lt_self hp).trans_le (min_le_right _ _)⟩

def Represents (u : U) (f : Map) (K : Kit) (j : Width) (x : Classes u) :=
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), At u (K.apply f j a η) x

theorem Represents.unique {x y : Classes u} (h : Represents u f K j x)
    (h' : Represents u f K j y) : x = y := by
  obtain ⟨a,h₁,h₂⟩ := (h.and h').exists
  obtain ⟨η,h₃,h₄⟩ := (h₁.and h₂).exists
  exact h₃.unique h₄ (Joined.refl h₃.good)

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.axial
