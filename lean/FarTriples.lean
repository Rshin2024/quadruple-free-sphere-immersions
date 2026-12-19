import Glued
import Labels

/-!
# Triple points on the four full source planes

The entire terminal fourth image is the closed bent disk and the old
annulus. We relate preimages of the full map to the labelled description,
without imposing any chart-radius cutoff, and check both end times.
-/

noncomputable section
open Set Metric MarkedDisks MarkedRound MarkedLabels
open scoped RealInnerProductSpace

namespace ChartMovie

variable {L η t : ℝ} {a : Fin 3 → ℝ} {X : FixedFoot.Point}

/-- The linear parametrization covers its full signed level plane. -/
theorem flat_height (ha : signOK a) (q : ℝ) :
    height a X = q * Real.sqrt 3 ↔ ∃ p : Plane, FourDisk.coords (flatChart a (p,q)) = X := by
  constructor
  · intro hh
    let Y := vector X.1 X.2.1 X.2.2
    have hproj : ⟪Y, MarkedFrame.ν a 0⟫ = q := by
      apply mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0)
      rw [mul_comm _ (Real.sqrt 3)]
      exact (MarkedBendBridge.signed_projection ha Y).symm.trans hh
    have hnormal : ⟪Y - q • MarkedFrame.ν a 0, MarkedFrame.ν a 0⟫ = 0 := by
      rw [inner_sub_left, hproj, real_inner_smul_left, real_inner_self_eq_norm_sq,
        MarkedFrame.unit ha, one_pow, mul_one, sub_self]
    obtain ⟨p,hp⟩ := onto_normal (MarkedFrame.unit ha 0) (MarkedFrame.straight a 0)
      (MarkedFrame.straight_normal ha 0) hnormal
    refine ⟨p,?_⟩
    change FourDisk.coords (q • MarkedFrame.ν a 0 + MarkedFrame.straight a 0 p) = X
    rw [hp,add_sub_cancel]
    rfl
  · rintro ⟨p,rfl⟩
    exact MarkedBendBridge.normal_height ha (MarkedFrame.straight_normal ha 0 p) q

/-- The old annulus has exactly the preimages of radius at least L. -/
theorem flat_annulus (ha : signOK a) (hL : 0 < L) :
    annulus a L X ↔
      ∃ p : Plane, L ≤ ‖p‖ ∧ FourDisk.coords (flatChart a (p,20*L)) = X := by
  have hdist (p : Plane) (h : height a (FourDisk.coords (flatChart a (p,20*L))) = level L) :
      normSq (FourDisk.coords (flatChart a (p,20*L)) - MarkedLabels.foot a L) = ‖p‖^2 := by
    rw [annulus_sq ha h, FourDisk.sq_formula, flat_norm ha]
    ring
  constructor
  · rintro ⟨hh,hr⟩
    obtain ⟨p,rfl⟩ := (flat_height ha (20*L)).mp hh
    rw [hdist p hh] at hr
    exact ⟨p,(sq_le_sq₀ hL.le (norm_nonneg _)).mp hr,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hh : height a (FourDisk.coords (flatChart a (p,20*L))) = level L :=
      (flat_height ha (20*L)).mpr ⟨p,rfl⟩
    exact ⟨hh,by rw [hdist p hh]; exact (sq_le_sq₀ hL.le (norm_nonneg _)).mpr hp⟩

/-- Both inclusions hold at the common rim. -/
theorem fourth_image (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 1 ≤ t) :
    X ∈ range (FourDisk.coords ∘ fourthStage a L η t) ↔
      completed a (MarkedFrame.frame a L 1) L η X := by
  have outer (p : Plane) (hp : L ≤ ‖p‖) :
      fourthStage a L η t p = flatChart a (p,20*L) := by
    rw [outer_formula ha hL he t hp,standard,
      rim_end (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 2))]
  rw [completed,flat_annulus ha hL]
  constructor
  · rintro ⟨p,rfl⟩
    rcases le_total ‖p‖ L with hp|hp
    · refine .inl ⟨⟨p,mem_closedBall_zero_iff.mpr hp⟩,?_⟩
      rw [fourth_after ha L η ht]
      rfl
    · exact .inr ⟨p,hp,by rw [Function.comp_apply,outer p hp]⟩
  · rintro (⟨p,rfl⟩|⟨p,hp,rfl⟩)
    · refine ⟨p.val,?_⟩
      rw [fourth_after ha L η ht]
      rfl
    · exact ⟨p, by rw [Function.comp_apply,outer p hp]⟩

/-! ## The full preimage criterion at every time -/

theorem retained_hit (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ)
    (X : FixedFoot.Point) (i : Fin 3) :
    hits label (complete hL he a t) X i.castSucc ↔
      X ∈ range ((family hL (fine he)).movie t i) := by
  constructor
  · rintro ⟨⟨k,p⟩|p,hk,hx⟩
    · have hki := Fin.castSucc_injective 3 (show k.castSucc = i.castSucc from hk)
      subst k
      exact ⟨p,hx⟩
    · exact (Fin.castSucc_ne_last i hk.symm).elim
  · rintro ⟨p,hp⟩
    exact ⟨.inl (i,p),rfl,hp⟩

theorem fourth_hit (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ)
    (X : FixedFoot.Point) :
    hits label (complete hL he a t) X 3 ↔
      X ∈ range (FourDisk.coords ∘ fourthStage a L η t) := by
  constructor
  · rintro ⟨⟨i,p⟩|p,hi,hx⟩
    · exact (Fin.castSucc_ne_last i hi).elim
    · exact ⟨p,hx⟩
  · rintro ⟨p,hp⟩
    exact ⟨.inr p,rfl,hp⟩

theorem full_criterion (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ)
    (X : FixedFoot.Point) :
    let R := fun i => X ∈ range ((family hL (fine he)).movie t i)
    ThreeAt (complete hL he a t) X ↔
      (R 0 ∧ R 1 ∧ R 2) ∨ ((R 0 ∧ R 1) ∨ (R 1 ∧ R 2) ∨ (R 2 ∧ R 0)) ∧
        X ∈ range (FourDisk.coords ∘ fourthStage a L η t) := by
  let D := family hL (fine he)
  have hi : ∀ x y, label x = label y → complete hL he a t x = complete hL he a t y → x = y :=
    D.same_sheet (clock_active hL t)
      (FourDisk.coords_injective.comp (entire_injective ha hL he t))
  have h0 : hits label (complete hL he a t) X 0 ↔ X ∈ range (D.movie t 0) :=
    retained_hit hL he a t X 0
  have h1 : hits label (complete hL he a t) X 1 ↔ X ∈ range (D.movie t 1) :=
    retained_hit hL he a t X 1
  have h2 : hits label (complete hL he a t) X 2 ↔ X ∈ range (D.movie t 2) :=
    retained_hit hL he a t X 2
  change ThreeAt _ X ↔ _
  rw [three_iff label _ X hi,threeOfFour,h0,h1,h2,fourth_hit]
  unfold D
  tauto

theorem full_terminal_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (X : FixedFoot.Point) :
    let D := family hL (fine he)
    ThreeAt (complete hL he a t) X ↔
      X ∈ three D ∨ anyPair D X ∧ completed a (MarkedFrame.frame a L 1) L η X := by
  have h := full_criterion ha hL he t X
  have hs : rise L t = L := by
    simp [rise,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t)]
  have hu : turn t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [Family.movie,hs,hu,fourth_image ha hL he (by linarith : 1 ≤ t)] at h
  exact h

/-! ## The terminal exterior and the complete triple locus -/

/-- No part of the fourth disk, including its bend and its foot, can
supply an old-axis hit. The outer plane supplies precisely the level cut. -/
theorem exterior_axis (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 1 ≤ t)
    (hp : pair X) : hits label (complete hL he a t) X 3 ↔ height a X = level L := by
  rw [fourth_hit,fourth_image ha hL he ht,completed,
    or_iff_right (no_axis ha hL he (MarkedFrame.frame_normal ha L 1) hp)]
  exact ⟨fun h => h.1,fun h => (chart_axis ha hp h).2⟩

/-- Outside the free ball the actual full-source triple points are
exactly zero and the three intersections of the axes with the old plane. -/
theorem far_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (hout : ¬ inside L X) :
    ThreeAt (complete hL he a t) X ↔ X ∈ axisPoints a L := by
  let D := family hL (fine he)
  have hpair : anyPair D X ↔ pair X := by
    obtain ⟨x,y,z⟩ := X
    obtain ⟨u,v,w⟩ := outside_pairs D hout
    exact or_congr u (or_congr v w)
  have hfourth (hp : pair X) :
      completed a (MarkedFrame.frame a L 1) L η X ↔ height a X = level L := by
    have h := exterior_axis ha hL he (by linarith : 1 ≤ t) hp
    rwa [fourth_hit,fourth_image ha hL he (by linarith : 1 ≤ t)] at h
  refine (full_terminal_iff ha hL he ht X).trans ?_
  rw [outside_three _ hout, hpair]
  exact or_congr Iff.rfl (and_congr_right hfourth)

theorem far_locus (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | (L/3)^2 < normSq (X - pole L) ∧ ThreeAt (complete hL he a t) X} =
      axisPoints a L := by
  ext X
  simp only [mem_ofPred_eq,← not_le]
  constructor
  · exact fun ⟨hout,h3⟩ => (far_iff ha hL he ht hout).mp h3
  · intro h
    have hout : ¬ inside L X := by
      rcases h with rfl | ⟨hp,_⟩
      · exact zero_outside hL
      · exact axis_outside hL hp
    exact ⟨hout,(far_iff ha hL he ht hout).mpr h⟩

/-- Even with all four source planes unbounded, every terminal triple
lies in the chart of radius 60L and the labelled criterion is exact. -/
theorem full_locus (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | ThreeAt (complete hL he a t) X} =
      chart (family hL (fine he)) a (MarkedFrame.frame a L 1) η := by
  ext X
  by_cases hin : inside L X
  · have hb : normSq X ≤ (60*L)^2 := by linarith [inside_norm hin,sq_nonneg L]
    rw [mem_ofPred_eq,chart,mem_ofPred_eq,and_iff_right hb]
    exact full_terminal_iff ha hL he ht X
  · rw [mem_ofPred_eq,chart_outside _ ha he (MarkedFrame.frame_normal ha L 1) hin]
    exact far_iff ha hL he ht hin

theorem twelve (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | ThreeAt (complete hL he a t) X}.ncard = 12 := by
  rw [full_locus ha hL he ht]
  exact twelve_actual ha hL (fine he) he

/-! ## Initial slice -/

theorem initial_locus (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : t ≤ -2) :
    {X | ThreeAt (complete hL he a t) X} = axisPoints (-a) L := by
  ext X
  obtain ⟨x,y,z⟩ := X
  have h0 : (x,y,z) ∈ range (original 0) ↔ x = 0 := by
    constructor
    · rintro ⟨p,hp⟩
      exact (congrArg Prod.fst hp).symm
    · rintro rfl
      exact ⟨WithLp.toLp 2 ![y,z],rfl⟩
  have h1 : (x,y,z) ∈ range (original 1) ↔ y = 0 := by
    constructor
    · rintro ⟨p,hp⟩
      exact (congrArg (fun X => X.2.1) hp).symm
    · rintro rfl
      exact ⟨WithLp.toLp 2 ![x,z],rfl⟩
  have h2 : (x,y,z) ∈ range (original 2) ↔ z = 0 := by
    constructor
    · rintro ⟨p,hp⟩
      exact (congrArg (fun X => X.2.2) hp).symm
    · rintro rfl
      exact ⟨WithLp.toLp 2 ![x,y],rfl⟩
  have hf : (x,y,z) ∈ range (FourDisk.coords ∘ fourthStage a L η t) ↔
      height (-a) (x,y,z) = level L := by
    have hh : height (-a) (x,y,z) = -height a (x,y,z) := by
      simp only [height,Pi.neg_apply,neg_mul,neg_add]
    rw [hh,neg_eq_iff_eq_neg,level,← neg_mul,flat_height ha]
    simp only [mem_range,Function.comp_apply,fourth_before ha L η ht]
  refine (full_criterion ha hL he t (x,y,z)).trans ?_
  simp only [Family.before _ (by linarith : t ≤ 0),h0,h1,h2,hf,
    axisPoints,pair,pole,mem_ofPred_eq,Prod.mk.injEq]

theorem initial_four (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : t ≤ -2) :
    {X | ThreeAt (complete hL he a t) X}.ncard = 4 := by
  rw [initial_locus ha hL he ht]
  apply axis_count _ hL
  intro i
  rcases ha i with h|h <;> simp [h]

/-! ## Explicit coordinates and source labels -/

private theorem signed_level (ha : signOK a) (i : Fin 3) (x : ℝ) :
    a i * x = level L ↔ x = level L * a i := by
  rcases ha i with h | h <;> simp [h,neg_eq_iff_eq_neg]

/-- Signed coordinate-axis cuts, in the global chart coordinates. -/
def oldFour (a : Fin 3 → ℝ) (L : ℝ) : Set FixedFoot.Point :=
  {pole 0,(level L * a 0,0,0),(0,level L * a 1,0),(0,0,level L * a 2)}

theorem axis_coordinates (ha : signOK a) (L : ℝ) : axisPoints a L = oldFour a L := by
  ext ⟨x,y,z⟩
  simp only [axisPoints,pair,oldFour,pole,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro (h|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩,h⟩)
    · exact .inl h
    all_goals simp only [height,mul_zero,zero_add,add_zero,signed_level ha] at h
    all_goals simp [h]
  · rintro (h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact .inl h
    all_goals simp [height,signed_level ha]

theorem far_coordinates (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | (L/3)^2 < normSq (X - pole L) ∧ ThreeAt (complete hL he a t) X} =
      oldFour a L := (far_locus ha hL he ht).trans (axis_coordinates ha L)

theorem far_four (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | (L/3)^2 < normSq (X - pole L) ∧ ThreeAt (complete hL he a t) X}.ncard = 4 := by
  rw [far_locus ha hL he ht,axis_count ha hL]

theorem initial_coordinates (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : t ≤ -2) :
    {X | ThreeAt (complete hL he a t) X} = oldFour (-a) L := by
  rw [initial_locus ha hL he ht]
  apply axis_coordinates
  intro i
  rcases ha i with h|h <;> simp [h]

private theorem final_retained (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (i : Fin 3) :
    hits label (complete hL he a t) X i.castSucc ↔ retained (family hL (fine he)) i X := by
  rw [retained_hit,Family.movie,retained]
  simp only [rise,turn,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1),mul_one]

/-- Exactly one exterior triple on each triple of distinct labels. -/
theorem far_by_label (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (X : FixedFoot.Point) :
    let H := hits label (complete hL he a t) X
    (¬ inside L X ∧ H 0 ∧ H 1 ∧ H 2 ↔ X = pole 0) ∧
    (¬ inside L X ∧ H 1 ∧ H 2 ∧ H 3 ↔ X = (level L*a 0,0,0)) ∧
    (¬ inside L X ∧ H 2 ∧ H 0 ∧ H 3 ↔ X = (0,level L*a 1,0)) ∧
    (¬ inside L X ∧ H 0 ∧ H 1 ∧ H 3 ↔ X = (0,0,level L*a 2)) := by
  obtain ⟨x,y,z⟩ := X
  let D := family hL (fine he)
  let H := hits label (complete hL he a t) (x,y,z)
  have h0 : H 0 ↔ retained D 0 (x,y,z) := final_retained hL he a ht 0
  have h1 : H 1 ↔ retained D 1 (x,y,z) := final_retained hL he a ht 1
  have h2 : H 2 ↔ retained D 2 (x,y,z) := final_retained hL he a ht 2
  have cut {P Q B : Prop} (hb : B → pair (x,y,z)) (hp : ¬ inside L (x,y,z) → (P ∧ Q ↔ B)) :
      (¬ inside L (x,y,z) ∧ P ∧ Q ∧ H 3) ↔ B ∧ height a (x,y,z) = level L := by
    have hh : ¬ inside L (x,y,z) ∧ P ∧ Q ↔ B :=
      ⟨fun h => (hp h.1).mp h.2,fun h => by
        have ho := axis_outside hL (hb h)
        exact ⟨ho,(hp ho).mpr h⟩⟩
    rw [← and_assoc (a := P),← and_assoc,hh]
    exact and_congr_right fun h => exterior_axis ha hL he (by linarith : 1 ≤ t) (hb h)
  unfold H at h0 h1 h2 cut
  dsimp only
  rw [h0,h1,h2]
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨fun h => (outside_three D h.1).mp h.2,fun h => by
      have ho := h.symm ▸ zero_outside hL
      exact ⟨ho,(outside_three D ho).mpr h⟩⟩
  · rw [cut (B := y=0 ∧ z=0) (fun h => .inr (.inl h))
      (fun ho => (outside_pairs D ho).2.1)]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨(signed_level ha 0 _).mp (by simpa [height] using h),rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp [height,signed_level ha]
  · rw [cut (B := z=0 ∧ x=0) (fun h => .inr (.inr h))
      (fun ho => (outside_pairs D ho).2.2)]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨rfl,(signed_level ha 1 _).mp (by simpa [height] using h),rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp [height,signed_level ha]
  · rw [cut (B := x=0 ∧ y=0) (fun h => .inl h)
      (fun ho => (outside_pairs D ho).1)]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨rfl,rfl,(signed_level ha 2 _).mp (by simpa [height] using h)⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp [height,signed_level ha]

open MarkedTips (pairCoord freeSq sqLen trimmed_two_bubble_iff two_tips_bubble_iff)

/-- Coordinate shared by both retained spherical tips in a bubble triple. -/
def sharedCoord (L : ℝ) := L + pairCoord (L/100) (L/10000)

/-- The two choices in the remaining coordinate. -/
def highCoord (L : ℝ) := L + Real.sqrt (freeSq (L/100) (L/10000))
def lowCoord (L : ℝ) := L + -Real.sqrt (freeSq (L/100) (L/10000))

private theorem meet_three {A B C D P Q R : Prop} (h1 : A ∧ B ↔ P) (h2 : A ∧ C ↔ Q)
    (h3 : A ∧ D ↔ R) : A ∧ B ∧ C ∧ D ↔ P ∧ Q ∧ R := by
  rw [← h1,← h2,← h3]
  tauto

private theorem turn_three {A B C : Prop} : A ∧ B ∧ C ↔ C ∧ A ∧ B := by tauto

/-- The two inner points for each label triple, in absolute coordinates. -/
theorem inner_by_label (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (X : FixedFoot.Point) :
    let H := hits label (complete hL he a t) X
    let c := sharedCoord L
    let u := highCoord L
    let v := lowCoord L
    (inside L X ∧ H 0 ∧ H 1 ∧ H 2 ↔ X = pole L ∨ X = pole (other L)) ∧
    (inside L X ∧ H 1 ∧ H 2 ∧ H 3 ↔ X = (u,c,c) ∨ X = (v,c,c)) ∧
    (inside L X ∧ H 2 ∧ H 0 ∧ H 3 ↔ X = (c,u,c) ∨ X = (c,v,c)) ∧
    (inside L X ∧ H 0 ∧ H 1 ∧ H 3 ↔ X = (c,c,u) ∨ X = (c,c,v)) := by
  obtain ⟨x,y,z⟩ := X
  let D := family hL (fine he)
  let F := MarkedFrame.frame a L 1
  let B := localBubble a F L η
  let H := hits label (complete hL he a t) (x,y,z)
  let A := inside L (x,y,z)
  have h0 : H 0 ↔ retained D 0 (x,y,z) := final_retained hL he a ht 0
  have h1 : H 1 ↔ retained D 1 (x,y,z) := final_retained hL he a ht 1
  have h2 : H 2 ↔ retained D 2 (x,y,z) := final_retained hL he a ht 2
  have r0 : A ∧ H 0 ↔ localTip D 0 (x-L) (y-L) (z-L) := by
    rw [h0,localTip,add_sub_cancel,add_sub_cancel,add_sub_cancel]
    exact and_congr_right fun h => closed_source D 0 h
  have r1 : A ∧ H 1 ↔ localTip D 1 (y-L) (z-L) (x-L) := by
    rw [h1,localTip,add_sub_cancel,add_sub_cancel,add_sub_cancel,
      show sqLen (y-L) (z-L) (x-L) = sqLen (x-L) (y-L) (z-L) by unfold sqLen; ring]
    exact and_congr_right fun h => closed_source D 1 h
  have r2 : A ∧ H 2 ↔ localTip D 2 (z-L) (x-L) (y-L) := by
    rw [h2,localTip,add_sub_cancel,add_sub_cancel,add_sub_cancel,
      show sqLen (z-L) (x-L) (y-L) = sqLen (x-L) (y-L) (z-L) by unfold sqLen; ring]
    exact and_congr_right fun h => closed_source D 2 h
  have r3 : A ∧ H 3 ↔ B (x-L) (y-L) (z-L) := by
    apply and_congr_right
    intro h
    have hn : ¬ annulus a L (x,y,z) := by
      rintro ⟨hh,hr⟩
      rw [annulus_sq ha hh] at hr
      linarith [inside_norm h,sq_pos_of_pos hL]
    unfold H
    rw [fourth_hit,fourth_image ha hL he (by linarith : 1 ≤ t),completed,or_iff_left hn]
    have heq : xyz (MarkedBendBridge.originAt L + vector (x-L) (y-L) (z-L)) = (x,y,z) := by
      change (L+(x-L),L+(y-L),L+(z-L)) = _
      rw [add_sub_cancel,add_sub_cancel,add_sub_cancel]
    refine exists_congr fun p => ?_
    rw [← xyz_injective.eq_iff,heq]
    rfl
  have hρ : 0 < L/100 := by positivity
  have hδ : 0 < L/10000 := by positivity
  have hs : L/10000 < L/100/10 := by linarith
  have tip (i : Fin 3) : MarkedTips.TipPatch (L/100) (localTip D i) :=
    localTip_good hL (fine he) i
  have bub : MarkedTips.BubblePatch (L/10000) B :=
    localBubble_good ha hL he (MarkedFrame.frame_normal ha L 1)
  refine ⟨?_,?_,?_,?_⟩
  · refine (and_congr Iff.rfl (and_congr h0 (and_congr h1 h2))).trans ?_
    exact inside_three hL (fine he)
  · refine (meet_three r1 r2 r3).trans ((trimmed_two_bubble_iff
      (x:=y-L) (y:=z-L) (z:=x-L) hρ (tip 1) (tip 2) bub.rotate_good).trans ?_)
    rw [two_tips_bubble_iff hδ hs]
    simp only [sub_eq_iff_eq_add',Prod.mk.injEq,sharedCoord,highCoord,lowCoord,and_or_left]
    exact or_congr turn_three turn_three
  · refine (meet_three r2 r0 r3).trans ((trimmed_two_bubble_iff
      (x:=z-L) (y:=x-L) (z:=y-L) hρ (tip 2) (tip 0)
      (MarkedTips.BubblePatch.rotate_good bub.rotate_good)).trans ?_)
    rw [two_tips_bubble_iff hδ hs]
    simp only [sub_eq_iff_eq_add',Prod.mk.injEq,sharedCoord,highCoord,lowCoord,and_or_left]
    exact or_congr turn_three.symm turn_three.symm
  · refine (meet_three r0 r1 r3).trans ((trimmed_two_bubble_iff
      (x:=x-L) (y:=y-L) (z:=z-L) hρ (tip 0) (tip 1) bub).trans ?_)
    rw [two_tips_bubble_iff hδ hs]
    simp only [sub_eq_iff_eq_add',Prod.mk.injEq,sharedCoord,highCoord,lowCoord,and_or_left]

private theorem combine_cases {A P B C : Prop} (hout : ¬ A ∧ P ↔ B)
    (hin : A ∧ P ↔ C) : P ↔ B ∨ C := by
  rw [← hout,← hin]
  tauto

/-- Each label triple gives one old point and two new points. -/
theorem terminal_by_label (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (X : FixedFoot.Point) :
    let H := hits label (complete hL he a t) X
    let c := sharedCoord L
    let u := highCoord L
    let v := lowCoord L
    (H 0 ∧ H 1 ∧ H 2 ↔ X ∈ ({pole 0,pole L,pole (other L)} : Set FixedFoot.Point)) ∧
    (H 1 ∧ H 2 ∧ H 3 ↔ X ∈ ({(level L*a 0,0,0),(u,c,c),(v,c,c)} : Set FixedFoot.Point)) ∧
    (H 2 ∧ H 0 ∧ H 3 ↔ X ∈ ({(0,level L*a 1,0),(c,u,c),(c,v,c)} : Set FixedFoot.Point)) ∧
    (H 0 ∧ H 1 ∧ H 3 ↔ X ∈ ({(0,0,level L*a 2),(c,c,u),(c,c,v)} : Set FixedFoot.Point)) := by
  obtain ⟨f,g,h,k⟩ := far_by_label ha hL he ht X
  obtain ⟨f',g',h',k'⟩ := inner_by_label ha hL he ht X
  simp only [mem_insert_iff,mem_singleton_iff]
  exact ⟨combine_cases f f',combine_cases g g',combine_cases h h',combine_cases k k'⟩

/-- The four sets correspond to label triples 012, 013, 123 and 203. -/
def twelvePoints (a : Fin 3 → ℝ) (L : ℝ) : Set FixedFoot.Point :=
  let c := sharedCoord L
  let u := highCoord L
  let v := lowCoord L
  ({pole 0,pole L,pole (other L)} ∪ {(0,0,level L*a 2),(c,c,u),(c,c,v)}) ∪
    ({(level L*a 0,0,0),(u,c,c),(v,c,c)} ∪ {(0,level L*a 1,0),(c,u,c),(c,v,c)})

/-- A global coordinate description for the actual full-plane maps. -/
theorem full_coordinates (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | ThreeAt (complete hL he a t) X} = twelvePoints a L := by
  have hi : ∀ x y, label x = label y → complete hL he a t x = complete hL he a t y → x = y :=
    (family hL (fine he)).same_sheet (clock_active hL t)
      (FourDisk.coords_injective.comp (entire_injective ha hL he t))
  ext X
  obtain ⟨f,g,h,k⟩ := terminal_by_label ha hL he ht X
  rw [mem_ofPred_eq,three_iff label _ X hi,threeOfFour]
  exact or_congr (or_congr f k) (or_congr g h)

theorem explicit_twelve (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | ThreeAt (complete hL he a t) X} = twelvePoints a L ∧
      (twelvePoints a L).ncard = 12 := by
  have h := full_coordinates ha hL he ht
  exact ⟨h,by rw [← h]; exact twelve ha hL he ht⟩

/-- The retained origin is the only spatial triple point shared by the
two end times. In particular the three exterior level cuts change sign. -/
theorem common_locus (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    {s : ℝ} (hs : s ≤ -2) (ht : 2 ≤ t) :
    {X | ThreeAt (complete hL he a s) X} ∩ {X | ThreeAt (complete hL he a t) X} =
      {pole 0} := by
  rw [initial_locus ha hL he hs]
  ext X
  rw [mem_inter_iff,mem_ofPred_eq,mem_singleton_iff]
  constructor
  · rintro ⟨h|⟨hp,hm⟩,h3⟩
    · exact h
    rcases (far_iff ha hL he ht (axis_outside hL hp)).mp h3 with h|⟨_,hu⟩
    · exact h
    have hn : height (-a) X = -height a X := by
      simp only [height,Pi.neg_apply,neg_mul,neg_add]
    have hl : 0 < level L := by unfold level; positivity
    linarith
  · rintro rfl
    exact ⟨.inl rfl,(far_iff ha hL he ht (zero_outside hL)).mpr (.inl rfl)⟩

end ChartMovie
end
#print axioms ChartMovie.fourth_image
#print axioms ChartMovie.full_terminal_iff
#print axioms ChartMovie.exterior_axis
#print axioms ChartMovie.far_locus
#print axioms ChartMovie.full_locus
#print axioms ChartMovie.twelve
#print axioms ChartMovie.initial_locus
#print axioms ChartMovie.initial_four
#print axioms ChartMovie.far_coordinates
#print axioms ChartMovie.far_four
#print axioms ChartMovie.initial_coordinates
#print axioms ChartMovie.far_by_label
#print axioms ChartMovie.inner_by_label
#print axioms ChartMovie.terminal_by_label
#print axioms ChartMovie.full_coordinates
#print axioms ChartMovie.explicit_twelve
#print axioms ChartMovie.common_locus
