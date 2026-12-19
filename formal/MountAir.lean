import MountEvents
import AccessMount

/-!
# The ascent in the chamber of the excluded point

A fixed vertical half-line in experiment coordinates connects to the
arrival ball above the box. The full mounted map is used for avoidance.
-/

noncomputable section
namespace Mount
open Set Filter Topology
open TestSpheres (Pt Param z Ready orientation corridor nearAxis up)
open SphereQ (S U Map)
open SphereQ.Access (Arrival entry outside)
open WallSwitch (distSq)
open scoped ContDiff

def air (X : Pt) := nearAxis X ∧ X.2.2 ≤ 3000
def clear (n : ℕ) (q : Param) (X : Pt) :=
  ∀ i, Active 0 n i → 0 < TestSpheres.residual q X (z i)

variable {n : ℕ} {X : Pt} {q : Param}

theorem air.upper (h : air X) (t : ℝ) (ht : 0 ≤ t) (hu : X.2.2+t ≤ 3000) :
    air (up X t) :=
  ⟨⟨TestSpheres.step_up_corridor h.1.1 t,by change -1 < X.2.2+t; linarith [h.1.2]⟩,hu⟩

theorem air.main (h : air X) : Main X :=
  ⟨TestSpheres.corridor_clear h.1.1,by linarith [h.1.2]⟩

theorem air.size (h : air X) : distSq 0 (box X) ≤ 6000^2 := by
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr h.1.1.1.le
  have h2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr h.1.1.2.le
  rw [sq_abs] at h1 h2
  have h3 := (sq_le_sq₀ (show 0 ≤ X.2.2+2000 by linarith [h.1.2])
    (by norm_num : (0:ℝ) ≤ 5000)).mpr (by linarith [h.2])
  simp only [distSq,box,sub_zero]
  linarith

theorem clear.upper (h : clear n q X) (hx : -1 < X.2.2) (t : ℝ) (ht : 0 ≤ t) :
    clear n q (up X t) := by
  intro i hi
  rcases ht.eq_or_lt with he|he
  · subst t
    simpa [up] using h i hi
  exact TestSpheres.exterior_above hx (TestSpheres.z_bounds i).1 (h i hi).le he

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u) {a : Pt}

theorem air_size (h : air X) : distSq 0 (W.C.toLocal (W.world X)) ≤ (6*W.L)^2 := by
  rw [world,W.C.left,encode,dist_smul,reflect_sq]
  calc
    _ ≤ W.scale^2 * 6000^2 := mul_le_mul_of_nonneg_left h.size (sq_nonneg _)
    _ = _ := by unfold scale; ring

theorem air_inside (h : air X) : W.world X ∈ u := by
  have hc := W.wall.inside (W.C.toLocal (W.world X)) (by nlinarith [W.air_size h])
  rwa [W.C.right] at hc

theorem air_avoids (hq : Ready q) (b : Signs) (hx : air X) (he : clear n q X) :
    W.world X ∉ range (W.slice 0 n q b) := by
  rintro ⟨y,hy⟩
  have hc := (ready_stage hq 0 n).config
  have hb : distSq 0 (W.C.toLocal (W.world X)) ≤ (12*W.L)^2 := by nlinarith [W.air_size hx]
  have hh := (W.window_fibre _ _ b hb hy).2
  rw [W.local_world] at hh
  obtain ⟨i,_,hl,hr⟩ := hc.locate hx.main hh
  exact (he i (((ready_stage hq 0 n).live_iff i).mp hl)).ne' hr

theorem outer_avoids (hq : Ready q) (n : ℕ) (b : Signs) :
    SphereQ.Access.outside f W.C W.L ⊆ (range (W.slice 0 n q b))ᶜ := by
  intro Y hY hm
  obtain ⟨y,hy⟩ := hm
  have hn : W.mounted (radii 0 n q) (weights 0 n) b y ≠ f y :=
    fun he => hY.1 ⟨y,he.symm.trans hy⟩
  have hd := (W.changed (ready_stage hq 0 n).config.valid b hn).2
  rw [slice] at hy
  rw [hy] at hd
  nlinarith [hY.2]

theorem entry_ball (h : corridor X) : distSq 0
    (W.encode (box (up X (3000-X.2.2))) - entry W.side W.L) ≤ (W.L/2)^2 := by
  have hz : W.encode (box (up X (3000-X.2.2))) - entry W.side W.L =
      W.scale • ((0,X.1,X.2.1) : Pt) := by
    apply Prod.ext
    · simp only [encode,reflect,box,up,entry,WallSwitch.origin,Prod.fst_sub,
        Prod.smul_fst,smul_eq_mul,scale]
      ring
    apply Prod.ext <;> simp [encode,reflect,box,up,entry,WallSwitch.origin]
  rw [hz,dist_smul]
  have ha := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr h.1.le
  have hb := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mpr h.2.le
  rw [sq_abs] at ha hb
  have he : distSq 0 (0,X.1,X.2.1) ≤ 1 := by simp only [distSq]; linarith
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg W.scale)
  unfold scale at hh ⊢
  nlinarith

def Entry (a : Pt) := ∀ Y, distSq 0 (Y - entry W.side W.L) ≤ (W.L/2)^2 →
  JoinedIn (SphereQ.Access.outside f W.C W.L) a (W.C.toWorld Y)

theorem entry_access (ha : W.Entry a) (hq : Ready q) (b : Signs)
    (hx : air X) (he : clear n q X) :
    JoinedIn (range (W.slice 0 n q b))ᶜ a (W.world X) := by
  have hj := (ha _ (W.entry_ball hx.1.1)).mono (W.outer_avoids hq n b)
  apply hj.trans
  let p : ℝ → Pt := fun t => up X ((1-t)*(3000-X.2.2))
  have hc : Continuous p := by unfold p up; fun_prop
  refine JoinedIn.ofLine (W.world_chart.smooth.continuous.comp hc).continuousOn
    (by simp [p,world]) (by simp [p,up]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hp := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2)
  have hu : X.2.2 + (1-t)*(3000-X.2.2) ≤ 3000 := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hx.2)]
  exact W.air_avoids hq b (hx.upper _ hp hu) (he.upper hx.1.2 _ hp)

theorem access (ha : Arrival f a W.C W.side W.L) (hq : Ready q) (b : Signs)
    (hx : air X) (he : clear n q X) :
    JoinedIn (range (W.slice 0 n q b))ᶜ a (W.world X) :=
  W.entry_access ha.ball hq b hx he

end Window
end Mount
