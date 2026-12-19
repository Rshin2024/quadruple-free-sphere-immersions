import TestRays

/-!
# Uniform mounting clearances and the removal intervals

The estimates hold on vertical tubes with nonzero width, on neighborhoods
of the cuts, and on whole parameter intervals during the successive
contractions. They concern the auxiliary spheres and the part of each
attachment inside the experiment.
-/

noncomputable section
namespace TestSpheres
open scoped ContDiff

variable {p : Param} {i j : Fin 5} {X : Pt} {t u ρ : ℝ}

theorem center_bounds (i : Fin 5) :
    3 ≤ sq (center (z i)) ∧ sq (center (z i)) ≤ 16275 ∧ z i ^ 3 ≤ 125 := by
  fin_cases i <;> norm_num [sq,center,z]

theorem center_increasing : StrictMono (fun i : Fin 5 => sq (center (z i))) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro k
  fin_cases k <;> simp [sq,center,z] <;> norm_num

theorem radius_positive (hu : |p.1| ≤ 1) (hv : |p.2| ≤ 1/1000) (i : Fin 5) :
    0 < radiusSq p (z i) := by
  have hv' := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (pow_nonneg (z_pos i).le 4)
  unfold radiusSq
  linarith [(abs_le.mp hu).1,(center_bounds i).1,(z_pow i).2.2]

theorem radius_upper (hu : p.1 ≤ 1) (hv : |p.2| ≤ 1/1000) (i : Fin 5) :
    radiusSq p (z i) < 130 ^ 2 := by
  have hv' := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 (pow_nonneg (z_pos i).le 4)
  unfold radiusSq
  linarith [(center_bounds i).2.1,(z_pow i).2.2]

theorem radius_smooth (h : 0 < radiusSq p (z i)) : ContDiffAt ℝ ∞ (fun q => radius q i) p := by
  exact (Real.contDiffAt_sqrt h.ne').comp p
    (show ContDiffAt ℝ ∞ (fun q => radiusSq q (z i)) p by unfold radiusSq; fun_prop)

/-- Clear top and bottom of a common box for the entire experiment. -/
theorem outside_box (hu : p.1 ≤ 1) (hv : |p.2| ≤ 1/1000)
    (hx : X.2.2 ≤ -300 ∨ 200 ≤ X.2.2 ∨ 140 ≤ |X.1| ∨ 160 ≤ |X.2.1|) (i : Fin 5) :
    0 < residual p X (z i) := by
  have hq := radius_upper hu hv i
  have hx1 := z_bounds i
  have hx2 : 1 ≤ z i ^ 2 ∧ z i ^ 2 ≤ 25 := by
    exact ⟨(z_pow i).1,by nlinarith [pow_le_pow_left₀ (z_pos i).le hx1.2 2]⟩
  have hx3 := (center_bounds i).2.2
  have hx3' := (z_pow i).2.1
  rw [residual_distance]
  simp only [sq,center,Prod.fst_sub,Prod.snd_sub]
  have a := sq_nonneg (X.1 - z i)
  have b := sq_nonneg (X.2.1 - z i ^ 2)
  have c := sq_nonneg (X.2.2 - -z i ^ 3)
  have lower {s : ℝ} (h : s ≤ -130 ∨ 130 ≤ s) : 130^2 ≤ s^2 := by
    rcases h with h|h
    · nlinarith [sq_nonneg (s+130)]
    · exact pow_le_pow_left₀ (by norm_num) h _
  rcases hx with h|h|h|h
  · linarith [lower (s := X.2.2 - -z i ^ 3) (.inl (by linarith))]
  · linarith [lower (s := X.2.2 - -z i ^ 3) (.inr (by linarith))]
  · rcases le_abs.mp h with h|h
    · linarith [lower (s := X.1 - z i) (.inr (by linarith))]
    · linarith [lower (s := X.1 - z i) (.inl (by linarith))]
  · rcases le_abs.mp h with h|h
    · linarith [lower (s := X.2.1 - z i ^ 2) (.inr (by linarith))]
    · linarith [lower (s := X.2.1 - z i ^ 2) (.inl (by linarith))]

def tube (i : Fin 5) (X : Pt) : Prop :=
  |X.1 - z i| ≤ 1/4 ∧ |X.2.1 - z i ^ 2| ≤ 1/4 ∧ X.2.2 ≤ 0

theorem tube_lower (h : tube i X) : lowerRegion X := by
  exact ⟨by linarith [(abs_le.mp h.1).1,(z_bounds i).1],
    by linarith [(abs_le.mp h.2.1).1,(z_pow i).1],h.2.2⟩

theorem down_tube (p : Param) (i : Fin 5) (ht : 0 ≤ t) : tube i (down p i t) :=
  ⟨by change |z i - z i| ≤ 1/4; norm_num,
   by change |z i ^ 2 - z i ^ 2| ≤ 1/4; norm_num,(down_region p i ht).2.2⟩

theorem tubes_disjoint (hi : tube i X) (hj : tube j X) : i = j := by
  have ha := abs_le.mp hi.1
  have hb := abs_le.mp hj.1
  rcases lt_trichotomy i j with h|h|h
  · linarith [z_gap h]
  · exact h
  · linarith [z_gap h]

theorem tube_avoids_corridor (h : tube i X) : ¬corridor X :=
  fun he => corridor_clear he (tube_lower h)

/-- Even the residual strips of half-width 1/8 are disjoint throughout
a descending tube. This includes the region where the neck is cut. -/
theorem strips_disjoint (hv : |p.2| ≤ 1/1000) (h : lowerRegion X)
    (hi : |residual p X (z i)| ≤ 1/8) (hj : |residual p X (z j)| ≤ 1/8) : i = j := by
  have ha := abs_le.mp hi
  have hb := abs_le.mp hj
  rcases lt_trichotomy i j with he|he|he
  · linarith [lower_gap hv h he]
  · exact he
  · linarith [lower_gap hv h he]

theorem pole_neighborhood (hv : |p.2| ≤ 1/1000) (h : 0 ≤ radiusSq p (z i)) :
    ∀ᶠ X in nhds (pole p i), tube i X ∧ |residual p X (z i)| ≤ 1/8 ∧
      ∀ j, i ≠ j → 1/8 < |residual p X (z j)| := by
  have hx : Continuous (fun X : Pt => |X.1 - z i|) := by fun_prop
  have hy : Continuous (fun X : Pt => |X.2.1 - z i ^ 2|) := by fun_prop
  have hz : Continuous (fun X : Pt => X.2.2) := by fun_prop
  have hr : Continuous (fun X => |residual p X (z i)|) := by unfold residual sq; fun_prop
  filter_upwards [hx.continuousAt.eventually_lt continuousAt_const
    (show |(pole p i).1 - z i| < 1/4 by norm_num [pole,axis]),
    hy.continuousAt.eventually_lt continuousAt_const
      (show |(pole p i).2.1 - z i ^ 2| < 1/4 by norm_num [pole,axis]),
    hz.continuousAt.eventually_lt continuousAt_const
      (show (pole p i).2.2 < 0 by linarith [pole_height p i]),
    hr.continuousAt.eventually_lt continuousAt_const
      (show |residual p (pole p i) (z i)| < 1/8 by rw [pole_on h]; norm_num)]
    with X ha hb hc hd
  have ht : tube i X := ⟨ha.le,hb.le,hc.le⟩
  exact ⟨ht,hd.le,fun _ hij => lt_of_not_ge fun hj =>
    hij (strips_disjoint hv (tube_lower ht) hd.le hj)⟩

/-- Stop at a specified nonzero radius before the i-th collapse. -/
def stop (i : Fin 5) (ρ : ℝ) := ρ ^ 2 - sq (center (z i))

theorem stop_negative (i : Fin 5) (hρ : 0 < ρ) (hs : ρ ≤ 1/4) : stop i ρ < 0 := by
  unfold stop
  nlinarith [(center_bounds i).1]

theorem stop_order (ρ : ℝ) (hij : i < j) : stop j ρ < stop i ρ :=
  sub_lt_sub_left (center_increasing hij) _

theorem stop_radius (i : Fin 5) (ρ : ℝ) : radiusSq (stop i ρ,0) (z i) = ρ ^ 2 := by
  simp only [radiusSq,stop]
  ring

/-- Before each stop all remaining spheres have positive radius, and
no four distinct test labels meet. -/
theorem removal_interval (hρ : 0 < ρ) (hl : stop i ρ ≤ u) (hu : u < 0) :
    (∀ j, i ≤ j → 0 < radiusSq (u,0) (z j)) ∧
    ∀ I : Four, Function.Injective I → ∀ X, ¬quadruple I (u,0) X := by
  refine ⟨?_,fun _ hI => cubic_no_quadruple hI hu.ne⟩
  intro j hj
  have he : sq (center (z i)) ≤ sq (center (z j)) := center_increasing.monotone hj
  simp only [radiusSq]
  unfold stop at hl
  nlinarith

theorem small_ball_tube (hX : sq (X - center (z i)) ≤ 1/16) : tube i X := by
  simp only [sq,center,Prod.fst_sub,Prod.snd_sub] at hX
  have h1 := sq_nonneg (X.1 - z i)
  have h2 := sq_nonneg (X.2.1 - z i ^ 2)
  have h3 := sq_nonneg (X.2.2 - -z i ^ 3)
  have hq {a : ℝ} (h : a ^ 2 ≤ 1/16) : |a| ≤ 1/4 :=
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith)
  refine ⟨hq (by linarith),hq (by linarith),?_⟩
  have he := hq (a := X.2.2 - -z i ^ 3) (by linarith)
  linarith [(abs_le.mp he).2,(z_pow i).2.1]

theorem stopping_clearance (ρ : ℝ) (hX : sq (X - center (z i)) ≤ 1/16) :
    (∀ j, i < j → residual (stop i ρ,0) X (z j) < -1/4) ∧
    (∀ j, i ≠ j → ¬tube j X) := by
  have ht := small_ball_tube hX
  refine ⟨?_,fun _ hj h => hj (tubes_disjoint ht h)⟩
  intro j hij
  have hg := lower_gap (p := (stop i ρ,0)) (by norm_num) (tube_lower ht) hij
  rw [residual_distance (stop i ρ,0) X (z i),stop_radius] at hg
  linarith [sq_nonneg ρ]

theorem stopping_sphere (hρ : 0 < ρ) (hs : ρ < 1/4)
    (h : residual (stop i ρ,0) X (z i) = 0) :
    sq (X - center (z i)) < 1/16 ∧
    (∀ j, i < j → residual (stop i ρ,0) X (z j) < -1/4) ∧
    (∀ j, i ≠ j → ¬tube j X) := by
  rw [residual_distance,stop_radius] at h
  have hX : sq (X - center (z i)) < 1/16 := by nlinarith
  exact ⟨hX,stopping_clearance ρ hX.le⟩

end TestSpheres
