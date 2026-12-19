import Round
import Frame

/-!
# Labelled terminal intersections on the whole coordinate chart

The first three patch maps have their original plane exteriors. The fourth
patch is separately completed by the unchanged annulus in its old plane.
All counts concern the stated local model. The relative degree theorem for
arbitrary movies is a separate topological argument.
-/

noncomputable section
open Set Filter Topology MarkedDisks MarkedProfile MarkedRound MarkedTips
open scoped ContDiff RealInnerProductSpace
namespace MarkedLabels

abbrev Pt := FixedFoot.Point
variable {L x y z t ε : ℝ} {w : Fin 3 → ℝ} {a : Fin 3 → ℝ} {F : Frame}

def inside (L : ℝ) (X : Pt) := normSq (X - pole L) ≤ (L / 3)^2

def retained (D : Family L) (i : Fin 3) (X : Pt) := X ∈ range (D.patch L 1 i)

def three (D : Family L) : Set Pt := {X | retained D 0 X ∧ retained D 1 X ∧ retained D 2 X}

def other (L : ℝ) := L + -2 * (L / 100) / 3

theorem other_bounds (hL : 0 < L) : 0 < other L ∧ other L < L := by
  unfold other
  constructor <;> linarith

theorem finalActive (hL : 0 < L) : Active L L 1 :=
  rounding hL ⟨zero_le_one,le_rfl⟩

/-- An image point with a nonzero axial coordinate lies within 2r of
its axis, including in the elbow. -/
theorem near_axis (D : Family L) (i : Fin 3) (h : retained D i (place i x y z)) :
    x = 0 ∨ (y - L)^2 + (z - L)^2 ≤ (2 * (L / 10))^2 := by
  obtain ⟨p,hp⟩ := h
  have hL := D.positive
  have ha := finalActive hL
  rcases le_or_gt (2 * (L / 10)) ‖p - center L‖ with hu|hu
  · rw [D.fixed ha _ hu] at hp
    left
    fin_cases i <;> simp [original,place] at hp <;> tauto
  right
  let q := revolve (D.arc L 1 i) (p - center L)
  have hm := D.arc_profile ha i le_rfl
  have hq : ‖q.1‖ ≤ 2 * (L / 10) := by
    unfold q
    rw [hm.image_radius hu.le]
    rcases (norm_nonneg (p - center L)).eq_or_lt with he | ht
    · rw [← he, hm.radius_zero]
      linarith
    exact (hm.bounds _ ⟨ht, hu⟩).2.le
  rw [Family.patch, disk_place] at hp
  change place i (L - q.2) (L + q.1 0) (L + q.1 1) = _ at hp
  have hyz : L + q.1 0 = y ∧ L + q.1 1 = z := by
    fin_cases i <;> simp [place] at hp <;> tauto
  rw [← hyz.1, ← hyz.2, add_sub_cancel_left, add_sub_cancel_left, ← plane_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hq

/-- The old double axes are fixed pointwise on both sheets. -/
theorem axis_fixed (D : Family L) (i : Fin 3) (h : y = 0 ∨ z = 0) :
    retained D i (place i 0 y z) := by
  let p : Plane := WithLp.toLp 2 ![y,z]
  refine ⟨p, ?_⟩
  have hL := D.positive
  have hp : 2 * (L / 10) ≤ ‖p - center L‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [plane_norm]
    change _ ≤ (y - L)^2 + (z - L)^2
    rcases h with rfl|rfl
    · linarith [sq_nonneg L, sq_nonneg (z - L)]
    · linarith [sq_nonneg L, sq_nonneg (y - L)]
  rw [D.fixed (finalActive hL) i hp]
  rfl

theorem pair_outside (hL : 0 < L)
    (hx : x = 0 ∨ (y-L)^2 + (z-L)^2 ≤ (2*(L/10))^2)
    (hy : y = 0 ∨ (x-L)^2 + (z-L)^2 ≤ (2*(L/10))^2)
    (hout : ¬ inside L (x,y,z)) : x = 0 ∧ y = 0 := by
  change ¬ (x-L)^2 + (y-L)^2 + (z-L)^2 ≤ (L/3)^2 at hout
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact ⟨rfl,rfl⟩
  · exfalso
    linarith [sq_pos_of_pos hL,sq_nonneg (z-L)]
  · exfalso
    linarith [sq_pos_of_pos hL,sq_nonneg (z-L)]
  · exact (hout (by linarith [sq_nonneg L,sq_nonneg (z-L)])).elim

/-- Outside the free ball every pair intersection is exactly its old axis. -/
theorem outside_pairs (D : Family L) (hout : ¬ inside L (x,y,z)) :
    (retained D 0 (x,y,z) ∧ retained D 1 (x,y,z) ↔ x=0 ∧ y=0) ∧
    (retained D 1 (x,y,z) ∧ retained D 2 (x,y,z) ↔ y=0 ∧ z=0) ∧
    (retained D 2 (x,y,z) ∧ retained D 0 (x,y,z) ↔ z=0 ∧ x=0) := by
  have h0 := near_axis (x:=x) (y:=y) (z:=z) D 0
  have h1 := near_axis (x:=y) (y:=x) (z:=z) D 1
  have h2 := near_axis (x:=z) (y:=x) (z:=y) D 2
  refine ⟨⟨fun h => pair_outside D.positive (h0 h.1) (h1 h.2) hout, ?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨axis_fixed (y:=0) (z:=z) D 0 (.inl rfl),axis_fixed (y:=0) (z:=z) D 1 (.inl rfl)⟩
  · rintro ⟨hy,hz⟩
    have h := h1 hy
    have k := h2 hz
    rw [add_comm] at h k
    exact pair_outside D.positive h k (by
      unfold inside normSq pole at hout ⊢
      simp only [Prod.fst_sub, Prod.snd_sub] at hout ⊢
      linarith)
  · rintro ⟨rfl,rfl⟩
    exact ⟨axis_fixed (y:=x) (z:=0) D 1 (.inr rfl),axis_fixed (y:=x) (z:=0) D 2 (.inr rfl)⟩
  · rintro ⟨hz,hx⟩
    have h := h0 hx
    rw [add_comm] at h
    exact pair_outside D.positive (h2 hz) h (by
      unfold inside normSq pole at hout ⊢
      simp only [Prod.fst_sub, Prod.snd_sub] at hout ⊢
      linarith)
  · rintro ⟨rfl,rfl⟩
    exact ⟨axis_fixed (y:=0) (z:=y) D 2 (.inl rfl),axis_fixed (y:=y) (z:=0) D 0 (.inr rfl)⟩

theorem outside_three (D : Family L) {X : Pt} (hout : ¬ inside L X) :
    X ∈ three D ↔ X = pole 0 := by
  obtain ⟨x,y,z⟩ := X
  obtain ⟨h,k,_⟩ := outside_pairs D hout
  constructor
  · rintro ⟨u,v,w⟩
    obtain ⟨rfl,rfl⟩ := h.mp ⟨u,v⟩
    obtain rfl := (k.mp ⟨v,w⟩).2
    rfl
  · simp only [pole, Prod.mk.injEq]
    rintro ⟨rfl,rfl,rfl⟩
    exact ⟨(h.mpr ⟨rfl,rfl⟩).1,k.mpr ⟨rfl,rfl⟩⟩

theorem closed_source (D : Family L) (i : Fin 3) {X : Pt} (hin : inside L X) :
    retained D i X ↔ ∃ p : RetainedDisk L, D.patch L 1 i p.val = X := by
  refine ⟨?_,fun ⟨p,hp⟩ => ⟨p.val,hp⟩⟩
  rintro ⟨p,hp⟩
  have hL := D.positive
  have hsmall : ‖p‖ ≤ 2*L := by
    by_contra! h
    rw [D.fixed_boundary (finalActive hL) i h.le] at hp
    rw [← hp] at hin
    unfold inside normSq original pole at hin
    fin_cases i <;> simp [place] at hin <;>
      linarith [sq_pos_of_pos hL, sq_nonneg (p 0 - L), sq_nonneg (p 1 - L)]
  exact ⟨⟨p,mem_closedBall_zero_iff.mpr hsmall⟩, hp⟩

theorem inside_three (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) {X : Pt} :
    inside L X ∧ X ∈ three (family hL hw) ↔ X = pole L ∨ X = pole (other L) := by
  obtain ⟨a,b,c⟩ := X
  let D := family hL hw
  let x := a-L
  let y := b-L
  let z := c-L
  have ha : L+x=a := add_sub_cancel _ _
  have hb : L+y=b := add_sub_cancel _ _
  have hc : L+z=c := add_sub_cancel _ _
  have h0 : localTip D 0 x y z ↔ inside L (a,b,c) ∧ retained D 0 (a,b,c) := by
    unfold localTip
    rw [ha,hb,hc]
    exact and_congr_right (fun h => (closed_source (X:=(a,b,c)) D 0 h).symm)
  have h1 : localTip D 1 y z x ↔ inside L (a,b,c) ∧ retained D 1 (a,b,c) := by
    unfold localTip
    rw [ha,hb,hc,show sqLen y z x = sqLen x y z by unfold sqLen;ring]
    exact and_congr_right (fun h => (closed_source (X:=(a,b,c)) D 1 h).symm)
  have h2 : localTip D 2 z x y ↔ inside L (a,b,c) ∧ retained D 2 (a,b,c) := by
    unfold localTip
    rw [ha,hb,hc,show sqLen z x y = sqLen x y z by unfold sqLen;ring]
    exact and_congr_right (fun h => (closed_source (X:=(a,b,c)) D 2 h).symm)
  have main : inside L (a,b,c) ∧ (a,b,c) ∈ three D ↔
      localTip D 0 x y z ∧ localTip D 1 y z x ∧ localTip D 2 z x y := by
    rw [h0,h1,h2]
    unfold three
    simp only [Set.mem_ofPred_eq]
    tauto
  have hρ : 0 < L/100 := by positivity
  rw [main, trimmed_three_iff hρ (localTip_good hL hw 0)
    (localTip_good hL hw 1) (localTip_good hL hw 2),three_tips_iff hρ]
  simp only [x,y,z,pole,other,Prod.mk.injEq,add_zero,sub_eq_iff_eq_add']

theorem zero_outside (hL : 0 < L) : ¬ inside L (pole 0) := by
  change ¬ (0-L)^2 + (0-L)^2 + (0-L)^2 ≤ (L/3)^2
  linarith [sq_pos_of_pos hL]

theorem three_eq (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) :
    three (family hL hw) = {pole 0,pole L,pole (other L)} := by
  ext X
  have h := inside_three (X:=X) hL hw
  simp only [mem_insert_iff,mem_singleton_iff]
  by_cases hin : inside L X
  · have hn : X ≠ pole 0 := fun e => zero_outside hL (e ▸ hin)
    rw [or_iff_right hn,← h, and_iff_right hin]
  · rw [outside_three _ hin,← h]
    simp [hin]

theorem count_three (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) :
    (three (family hL hw)).ncard = 3 := by
  have hp := other_bounds hL
  apply Set.ncard_eq_three.mpr
  refine ⟨pole 0,pole L,pole (other L),?_,?_,?_,three_eq hL hw⟩ <;>
    intro e <;> have := congrArg Prod.fst e <;> simp [pole] at this <;> linarith

/-! ## The unchanged outer annulus and the complete four-sheet count -/

def height (a : Fin 3 → ℝ) (X : Pt) := a 0 * X.1 + a 1 * X.2.1 + a 2 * X.2.2
def level (L : ℝ) := 20 * L * Real.sqrt 3
def foot (a : Fin 3 → ℝ) (L : ℝ) : Pt :=
  (a 0 * (level L / 3),a 1 * (level L / 3),a 2 * (level L / 3))

def annulus (a : Fin 3 → ℝ) (L : ℝ) (X : Pt) :=
  height a X = level L ∧ L^2 ≤ normSq (X - foot a L)

def pair (X : Pt) :=
  (X.1=0 ∧ X.2.1=0) ∨ (X.2.1=0 ∧ X.2.2=0) ∨ (X.2.2=0 ∧ X.1=0)

def completed (a : Fin 3 → ℝ) (F : Frame) (L ε : ℝ) (X : Pt) :=
  X ∈ range (fourthPatch a F L L ε) ∨ annulus a L X

def anyPair (D : Family L) (X : Pt) :=
  (retained D 0 X ∧ retained D 1 X) ∨ (retained D 1 X ∧ retained D 2 X) ∨
    (retained D 2 X ∧ retained D 0 X)

/-- The chart of radius 3b = 60L. The unchanged fourth annulus starts
at radius L about its own foot in the plane of height b = 20L. -/
def chart (D : Family L) (a : Fin 3 → ℝ) (F : Frame) (ε : ℝ) : Set Pt :=
  {X | normSq X ≤ (60*L)^2 ∧ (X ∈ three D ∨ anyPair D X ∧ completed a F L ε X)}

def axisPoints (a : Fin 3 → ℝ) (L : ℝ) : Set Pt :=
  {X | X = pole 0 ∨ (pair X ∧ height a X = level L)}

theorem level_sq (L : ℝ) : level L ^ 2 = 1200 * L^2 := by
  unfold level
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem sign_sq (ha : ∀ i, a i = -1 ∨ a i = 1) (i : Fin 3) : (a i)^2 = 1 := by
  rcases ha i with h|h <;> simp [h]

theorem annulus_sq (ha : ∀ i, a i = -1 ∨ a i = 1) {X : Pt}
    (hx : height a X = level L) :
    normSq (X - foot a L) = normSq X - (20*L)^2 := by
  obtain ⟨x,y,z⟩ := X
  have hh := congrArg (fun q => q * level L) hx
  simp only [height] at hh
  have hs (i : Fin 3) := congrArg (fun q => q * level L ^ 2) (sign_sq ha i)
  simp only [normSq,foot,Prod.fst_sub,Prod.snd_sub]
  linarith only [hs 0,hs 1,hs 2,hh,level_sq L]

theorem axis_norm (ha : ∀ i, a i = -1 ∨ a i = 1) {X : Pt} (hp : pair X)
    (hx : height a X = level L) :
    normSq X = 1200 * L^2 := by
  obtain ⟨x,y,z⟩ := X
  rw [← level_sq,← hx]
  simp only [pair] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [normSq,height,mul_pow,sign_sq ha]

theorem chart_axis (ha : ∀ i, a i = -1 ∨ a i = 1) {X : Pt} (hp : pair X)
    (hx : height a X = level L) :
    normSq X ≤ (60*L)^2 ∧ annulus a L X := by
  have he := axis_norm ha hp hx
  exact ⟨by linarith [sq_nonneg L],hx,by rw [annulus_sq ha hx, he]; linarith [sq_nonneg L]⟩

theorem axis_outside (hL : 0 < L) {X : Pt} (hp : pair X) : ¬ inside L X := by
  obtain ⟨x,y,z⟩ := X
  simp only [pair] at hp
  change ¬ (x-L)^2 + (y-L)^2 + (z-L)^2 ≤ (L/3)^2
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith [sq_pos_of_pos hL,sq_nonneg (z-L)]
  · linarith [sq_pos_of_pos hL,sq_nonneg (x-L)]
  · linarith [sq_pos_of_pos hL,sq_nonneg (y-L)]

theorem no_axis (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F)
    {X : Pt} (hp : pair X) : X ∉ range (fourthPatch a F L L ε) := by
  rintro ⟨p,rfl⟩
  let u := slice hL he ⟨hL.le,le_rfl⟩ hF p
  have hn := axis_outside hL hp
  have hrad : L/3 ≤ ‖MarkedBendBridge.locate u - MarkedBendBridge.originAt L‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [← MarkedBendBridge.point_normSq]
    exact le_of_not_ge hn
  have hh := MarkedBendBridge.terminal_off_doubles ha he u hrad
  let Y := MarkedBendBridge.locate u
  change pair (xyz Y) at hp
  change MarkedTips.Exterior.OffDoubles L _ (MarkedBendBridge.point Y) at hh
  simp only [MarkedTips.Exterior.OffDoubles,MarkedBendBridge.point] at hh
  simp only [pair,xyz] at hp
  tauto

theorem chart_outside (D : Family L) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) {X : Pt} (hout : ¬ inside L X) :
    X ∈ chart D a F ε ↔ X ∈ axisPoints a L := by
  have hpair : anyPair D X ↔ pair X := by
    obtain ⟨x,y,z⟩ := X
    obtain ⟨h,k,m⟩ := outside_pairs D hout
    exact or_congr h (or_congr k m)
  simp only [chart, axisPoints, mem_ofPred_eq, outside_three D hout, hpair, completed]
  constructor
  · rintro ⟨_,h|⟨hp,h|h⟩⟩
    · exact .inl h
    · exact (no_axis ha D.positive he hF hp h).elim
    · exact .inr ⟨hp,h.1⟩
  · rintro (rfl | ⟨hp,h⟩)
    · exact ⟨by simpa [normSq,pole] using sq_nonneg (60*L), .inl rfl⟩
    obtain ⟨hr,hh⟩ := chart_axis ha hp h
    exact ⟨hr,.inr ⟨hp,.inr hh⟩⟩

theorem inside_norm {X : Pt} (hin : inside L X) : normSq X ≤ (3*L)^2 := by
  obtain ⟨x,y,z⟩ := X
  change (x-L)^2 + (y-L)^2 + (z-L)^2 ≤ (L/3)^2 at hin
  unfold normSq
  linarith only [hin,sq_nonneg L,sq_nonneg (x-2*L),sq_nonneg (y-2*L),sq_nonneg (z-2*L)]

theorem chart_inside (D : Family L) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) {X : Pt} (hin : inside L X) :
    X ∈ chart D a F ε ↔ X ∈ terminalLocus D (fourthPatch a F L L ε) := by
  let g := fourthPatch a F L L ε
  have hi : ∀ p q, diskLabel p = diskLabel q →
      D.assembly L 1 g p = D.assembly L 1 g q → p = q := by
    intro p q hl hab
    exact include_injective (D.same_sheet (finalActive D.positive)
      (fourth_ok ha D.positive he ⟨D.positive.le,le_rfl⟩ hF).injective _ _ hl hab)
  have hhit (i : Fin 3) :
      hits diskLabel (D.assembly L 1 g) X i.castSucc ↔ retained D i X :=
    (hit_retained D g X i).trans (closed_source D i hin).symm
  have h3 : hits diskLabel (D.assembly L 1 g) X 3 ↔ completed a F L ε X := by
    have hn : ¬ annulus a L X := by
      rintro ⟨hh,hr⟩
      rw [annulus_sq ha hh] at hr
      linarith [inside_norm hin,sq_pos_of_pos D.positive]
    rw [completed,or_iff_left hn]
    exact hit_added D g X
  have hX : normSq X ≤ (60*L)^2 := by linarith [inside_norm hin,sq_nonneg L]
  have hter : X ∈ terminalLocus D g ↔ threeOfFour (hits diskLabel (D.assembly L 1 g) X) :=
    (and_iff_right hin).trans (three_iff diskLabel _ X hi)
  have h0 : hits diskLabel (D.assembly L 1 g) X 0 ↔ retained D 0 X := hhit 0
  have h1 : hits diskLabel (D.assembly L 1 g) X 1 ↔ retained D 1 X := hhit 1
  have h2 : hits diskLabel (D.assembly L 1 g) X 2 ↔ retained D 2 X := hhit 2
  rw [hter,threeOfFour,h0,h1,h2,h3]
  simp only [chart,three,anyPair,mem_ofPred_eq,and_iff_right hX]
  tauto

theorem chart_eq (D : Family L) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) :
    chart D a F ε = terminalLocus D (fourthPatch a F L L ε) ∪ axisPoints a L := by
  ext X
  rw [mem_union]
  by_cases hin : inside L X
  · have hn : X ∉ axisPoints a L := by
      rintro (rfl|⟨h,_⟩)
      · exact zero_outside D.positive hin
      · exact axis_outside D.positive h hin
    rw [or_iff_left hn]
    exact chart_inside D ha he hF hin
  · have hn : X ∉ terminalLocus D (fourthPatch a F L L ε) := fun h => hin h.1
    rw [or_iff_right hn]
    exact chart_outside D ha he hF hin

theorem axis_count (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) :
    (axisPoints a L).ncard = 4 := by
  let v (i : Fin 3) := a i * level L
  have hv (i : Fin 3) : v i ≠ 0 :=
    mul_ne_zero (by rcases ha i with h|h <;> simp [h]) (by unfold level; positivity)
  have he (i : Fin 3) (t : ℝ) : a i * t = level L ↔ t = v i := by
    constructor
    · intro h
      unfold v
      rw [← h, ← mul_assoc, ← pow_two, sign_sq ha, one_mul]
    · rintro rfl
      unfold v
      rw [← mul_assoc, ← pow_two, sign_sq ha, one_mul]
  apply Set.ncard_eq_four.mpr
  refine ⟨pole 0,(v 0,0,0),(0,v 1,0),(0,0,v 2),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [pole,hv,Ne.symm (hv _)]
  apply Set.ext
  rintro ⟨x,y,z⟩
  simp only [axisPoints,pair,pole,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (h|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩,h⟩)
    · exact .inl h
    all_goals simp only [height,mul_zero,zero_add,add_zero,he] at h
    all_goals simp [h]
  · rintro (h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact .inl h
    all_goals simp [height,he]

/-- Eight inner triples and the four old ones, including the annulus.
The old three with label four are beyond the moving radius-L subdisk. -/
theorem twelve (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) (he : ε ∈ Ioc 0 (L/1000000))
    (hF : Normal a L F) :
    (chart (family hL hw) a F ε).ncard = 12 := by
  have h1 := eight_preimages ha hL hw he hF
  have h2 := axis_count ha hL
  have hd : Disjoint (terminalLocus (family hL hw) (fourthPatch a F L L ε)) (axisPoints a L) := by
    rw [Set.disjoint_left]
    rintro X h (rfl | ⟨hp,_⟩)
    · exact zero_outside hL h.1
    · exact axis_outside hL hp h.1
  rw [chart_eq _ ha he hF,Set.ncard_union_eq hd
    (Set.finite_of_ncard_pos (by rw [h1];decide)) (Set.finite_of_ncard_pos (by rw [h2];decide)),h1,h2]

/-! ## The signed crossing on the diagonal from the old triple to the pole -/

def crossing (L : ℝ) := L - (L / 10000) / Real.sqrt 3

theorem crossing_bounds (hL : 0 < L) : other L < crossing L ∧ crossing L < L := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have hu : L / 10000 / Real.sqrt 3 < L/10000 := by
    rw [div_lt_iff₀ hr]
    linarith [mul_lt_mul_of_pos_left sqrt_three_bounds.1 hL]
  have hd : 0 < L / 10000 / Real.sqrt 3 := by positivity
  unfold other crossing
  constructor <;> linarith

theorem crossing_iff (hL : 0 < L) (ht : t ≤ L) :
    (t-L)^2 + (t-L)^2 + (t-L)^2 = (L/10000)^2 ↔ t = crossing L := by
  have hh : (t-L)^2 + (t-L)^2 + (t-L)^2 = ((L-t)*Real.sqrt 3)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [hh,sq_eq_sq₀ (mul_nonneg (sub_nonneg.mpr ht) (Real.sqrt_nonneg _)) (by positivity),
    ← eq_div_iff (by positivity : Real.sqrt 3 ≠ 0), crossing]
  constructor <;> intro h <;> linarith

theorem diagonal_upper (hL : 0 < L) (ht : t ∈ Icc 0 L) :
    normSq (pole t) ≤ (2*L)^2 := by
  unfold normSq pole
  linarith [sq_nonneg L,(sq_le_sq₀ ht.1 hL.le).mpr ht.2]

theorem diagonal_hit (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (ht : t ∈ Icc 0 L) :
    completed a F L ε (pole t) ↔ t = crossing L := by
  rw [← crossing_iff hL ht.2]
  have hup := diagonal_upper hL ht
  constructor
  · rintro (⟨p,hp⟩|⟨hb,hr⟩)
    · have hi := (fourth_ok ha hL he ⟨hL.le,le_rfl⟩ hF).enclosed p
      rw [hp] at hi
      change MarkedClearance.Fourth L L (L/10000) ε t t t at hi
      cases hi with
      | sphere hs => exact hs
      | exit q e hq hm hc =>
        have hδ : 0 < L/10000 := by positivity
        linarith [MarkedClearance.exit_clearance hδ he.1.le (by linarith [he.2]) hq hm,ht.2]
      | outer u v r hs hu hv hr =>
        have hsmall (b : ℝ) (h : |t-b| ≤ 3*ε) : b^2 ≤ (3*L/2)^2 := by
          obtain ⟨h1,h2⟩ := abs_le.mp h
          apply sq_le_sq' <;> linarith [he.2,ht.1,ht.2]
        linarith [hsmall _ hu,hsmall _ hv,hsmall _ hr,sq_pos_of_pos hL]
      | base u v r hu hv hr hh =>
        have up (b : ℝ) (h : |b| ≤ 1) : b*t ≤ t := by
          simpa using mul_le_mul_of_nonneg_right (abs_le.mp h).2 ht.1
        linarith [up _ hu,up _ hv,up _ hr,ht.2]
    · rw [annulus_sq ha hb] at hr
      linarith [sq_pos_of_pos hL]
  · intro h
    have hs : localBubble a F L ε (t-L) (t-L) (t-L) :=
      (localBubble_good ha hL he hF (.inl (sub_nonpos.mpr ht.2))).mpr h
    obtain ⟨p,hp⟩ := hs.2
    left
    refine ⟨p,?_⟩
    rw [fourthPatch,hp]
    change (L+(t-L),L+(t-L),L+(t-L)) = (t,t,t)
    simp

/-! ## Coorientations from the actual source derivatives -/

def basis (i : Fin 2) : Plane := WithLp.toLp 2 (fun j => if i = j then 1 else 0)

def cross (U V : Pt) : Pt :=
  (U.2.1*V.2.2-U.2.2*V.2.1, U.2.2*V.1-U.1*V.2.2, U.1*V.2.1-U.2.1*V.1)

/-- The middle plane lists its transverse coordinates in the reverse
cyclic order. This choice puts all three initial normals along +eᵢ. -/
def orient (i : Fin 3) (U V : Pt) : Pt :=
  if i = 1 then cross V U else cross U V

def normal (f : Fin 3 → Plane → Pt) (i : Fin 3) (p : Plane) :=
  orient i (fderiv ℝ (f i) p (basis 0)) (fderiv ℝ (f i) p (basis 1))

theorem oriented_plane (i : Fin 3) :
    orient i (original i (basis 0)) (original i (basis 1)) = place i 1 0 0 := by
  fin_cases i <;> norm_num [orient,cross,original,place,basis]

theorem initial_derivative (i : Fin 3) (p v : Plane) :
    fderiv ℝ (original i) p v = original i v := by
  let A := (frame i).comp (ContinuousLinearMap.id ℝ Plane |>.prod
    (0 : Plane →L[ℝ] ℝ))
  have he : original i = ⇑A := by
    funext u
    change place i 0 (u 0) (u 1) = place i (-(0:ℝ)) (u 0) (u 1)
    rw [neg_zero]
  rw [he,A.fderiv]

theorem plane_normal (i : Fin 3) (p : Plane) : normal original i p = place i 1 0 0 := by
  rw [normal,initial_derivative,initial_derivative,oriented_plane]

theorem moving_normal (D : Family L) {s τ : ℝ} (h : Active L s τ) (i : Fin 3) :
    normal (D.patch s τ) i (center s) = place i 1 0 0 := by
  rw [normal,(D.marked h i).2,(D.marked h i).2,oriented_plane]

theorem old_normal (D : Family L) (i : Fin 3) :
    D.patch L 1 i 0 = pole 0 ∧ normal (D.patch L 1) i 0 = place i 1 0 0 := by
  have hL := D.positive
  have hu : 2 * (L /10) < ‖(0:Plane) - center L‖ := by
    apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [plane_norm]
    change _ < (0-L)^2 + (0-L)^2
    linarith [sq_pos_of_pos hL]
  have hnear : D.patch L 1 i =ᶠ[𝓝 (0:Plane)] original i := by
    have hn : ContinuousAt (fun p : Plane => ‖p - center L‖) 0 :=
      (continuous_id.sub continuous_const).norm.continuousAt
    filter_upwards [hn.eventually (lt_mem_nhds hu)] with p hp
    exact D.fixed (finalActive hL) i hp.le
  constructor
  · rw [hnear.self_of_nhds]
    fin_cases i <;> rfl
  · rw [normal,hnear.fderiv_eq,initial_derivative,initial_derivative,oriented_plane]

theorem norm_partial {u : Plane} (hu : u ≠ 0) (i : Fin 2) :
    fderiv ℝ (fun x : Plane => ‖x‖) u (basis i) = u i / ‖u‖ := by
  have hd : DifferentiableAt ℝ (fun x : Plane => ‖x‖) u :=
    (contDiffAt_norm ℝ (n := 1) hu).differentiableAt one_ne_zero
  have h := fderiv_norm_sq_apply u
  simp_rw [pow_two] at h
  rw [fderiv_fun_mul hd hd] at h
  have h' := congrArg (fun A : Plane →L[ℝ] ℝ => A (basis i)) h
  have he : ⟪u,basis i⟫ = u i := by
    fin_cases i <;> simp [PiLp.inner_apply,basis]
  simp only [add_apply,smul_apply,
    innerSL_apply_apply,he,smul_eq_mul,two_smul] at h'
  apply (eq_div_iff (norm_ne_zero_iff.mpr hu)).mpr
  linarith

theorem spherical_near (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (i : Fin 3) (ht : 0 < t)
    (hd : ((family hL hw).arc L 1 i).w t = 2 * (L/100)/3) :
    let m := (family hL hw).arc L 1 i
    ∀ᶠ u in 𝓝 t, (m.R u)^2 + (m.w u - L/100)^2 = (L/100)^2 := by
  let m := (family hL hw).arc L 1 i
  let ρ := L / 100
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hm : Profile m _ _ := (family hL hw).arc_profile (finalActive hL) i (le_max_left _ t)
  have hct : ContinuousAt m.w t := (hm.depth t ⟨ht.le,le_max_right _ _⟩).continuousAt
  have hd' : m.w t = 2 * ρ/3 := hd
  have hi : ∀ᶠ u in 𝓝 t, m.w u ∈ Ioo 0 ρ :=
    hct.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hs := retained_sizes hL (hw i)
  have hη : w i ≤ ρ / 100 := by unfold ρ; linarith [(hw i).2]
  filter_upwards [hi,lt_mem_nhds ht] with u hu hu'
  have hb : m.w u < L - w i := by unfold ρ at hu hη; linarith [hu.2]
  have hr : (m.R u)^2 = MarkedBendBridge.rearRadius ρ (w i) (m.w u - ρ)^2 := by
    refine ((hs.pre_elbow hb).mp ?_).2
    refine ⟨u,hu'.le,?_,?_⟩ <;> unfold m <;> rw [Family.end_arc] <;> rfl
  have hcut : m.w u - ρ ≤ cut ρ (w i) := by
    linarith [MarkedBendBridge.cut_lower hρ (hw i).1.le hη, hu.2]
  have hsq : 0 ≤ ρ^2 - (m.w u-ρ)^2 :=
    sub_nonneg.mpr (sq_le_sq' (by linarith [hu.1]) (by linarith [hu.2]))
  change (m.R u)^2 + (m.w u-ρ)^2 = ρ^2
  rw [hr,MarkedBendBridge.rear_spherical hρ (hw i).1 hcut,Real.sq_sqrt hsq,sub_add_cancel]

variable {m : Meridian} {b r ρ k : ℝ}

theorem sphere_speed (hm : Profile m r b) (ht : t ∈ Ioc 0 b)
    (hρ : 0 < ρ) (hw : m.w t = 2*ρ/3)
    (hs : ∀ᶠ u in 𝓝 t, (m.R u)^2 + (m.w u-ρ)^2 = ρ^2) :
    m.R t * deriv m.R t = ρ/3 * deriv m.w t ∧ 0 < deriv m.R t := by
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le,ht.2⟩
  have hR := ((hm.radius t ht').differentiableAt (by simp)).hasDerivAt
  have hW := ((hm.depth t ht').differentiableAt (by simp)).hasDerivAt
  have hd := (hR.pow 2).add ((hW.sub_const ρ).pow 2)
  have hh := (hd.congr_of_eventuallyEq (f₁:=fun _ => ρ^2) (hs.mono (fun _ h => h.symm))).deriv
  rw [deriv_const'] at hh
  norm_num [hw] at hh
  have he : m.R t * deriv m.R t = ρ/3 * deriv m.w t := by linarith
  refine ⟨he,?_⟩
  have hf := hm.velocity _ ht'
  rcases hf.1.eq_or_lt with h|h
  · exact hf.2 h.symm
  · exact pos_of_mul_pos_right (he.trans_gt (mul_pos (by positivity) h)) (hm.radius_pos ht).le

theorem speed_coordinates (hm : Profile m r b) (ht : t ∈ Ioc 0 b)
    (hρ : 0 < ρ) (hsq : t^2 = k^2 + k^2) (hk : scale m t * k = -2*ρ/3)
    (hr : m.R t * deriv m.R t = ρ/3 * deriv m.w t) :
    scale m t + 2 * (deriv (scale m) t * (k/t) * k) = deriv m.R t ∧
    deriv m.w t * (k/t) = -2 * deriv m.R t := by
  have ht0 := ht.1.ne'
  constructor
  · rw [hm.scale_deriv ht]
    field_simp
    linarith only [congrArg (fun q => deriv (scale m) t * q) hsq]
  · have he : m.R t * k = (-2*ρ/3)*t := by
      unfold scale at hk
      field_simp at hk
      linarith
    field_simp
    apply mul_left_cancel₀ hρ.ne'
    linarith only [congrArg (fun q => q*k) hr,congrArg (fun q => q*deriv m.R t) he]

theorem cross_formula (i : Fin 3) (s d v : ℝ) (h : s + 2*d = v) :
    orient i (place i (2*v) (s+d) d) (place i (2*v) d (s+d)) =
      place i (s*v) (-2*(s*v)) (-2*(s*v)) := by
  subst v
  fin_cases i <;> simp [orient,place,cross] <;>
    constructor <;> try constructor
  all_goals ring

theorem at_diagonal (hm : Profile m r b) (i : Fin 3) (p : Plane)
    (hp : ‖p - center L‖ ≤ b) (hρ : 0 < ρ)
    (hx : disk i L m p = pole (L + -2*ρ/3)) :
    let u := p - center L
    let t := ‖u‖
    0 < t ∧ m.w t = 2*ρ/3 ∧ u 0 = u 1 ∧ scale m t * u 0 = -2*ρ/3 := by
  let u := p - center L
  let t := ‖u‖
  rw [disk_place] at hx
  change place i (L - m.w t) (L + (scale m t • u) 0) (L + (scale m t • u) 1) = _ at hx
  have he : m.w t = 2*ρ/3 ∧ scale m t * u 0 = -2*ρ/3 ∧ scale m t * u 1 = -2*ρ/3 := by
    fin_cases i <;> simp [pole,place] at hx <;> exact ⟨by linarith,by linarith,by linarith⟩
  have ht : 0 < t := by
    rcases (norm_nonneg u).eq_or_lt with h|h
    · have hz : m.w t = 0 := h.symm ▸ hm.pole
      linarith [he.1]
    exact h
  have hs : 0 < scale m t := div_pos (hm.radius_pos ⟨ht,hp⟩) ht
  exact ⟨ht,he.1,mul_left_cancel₀ hs.ne' (he.2.1.trans he.2.2.symm),he.2.1⟩

theorem partials (hm : Profile m r b) (i : Fin 3) (p : Plane)
    (hp : ‖p - center L‖ ≤ b) (hpos : 0 < ‖p - center L‖)
    (he : (p - center L) 0 = (p - center L) 1) (e : Fin 2) :
    let u := p - center L
    let t := ‖u‖
    let d := deriv (scale m) t * (u 0 / t) * u 0
    fderiv ℝ (disk i L m) p (basis e) =
      place i (-(deriv m.w t * (u 0 / t)))
        (scale m t * basis e 0 + d) (scale m t * basis e 1 + d) := by
  have hn := norm_pos_iff.mp hpos
  have hu : (p - center L) e = (p - center L) 0 := by
    fin_cases e
    · rfl
    · exact he.symm
  dsimp only
  rw [disk_deriv hm hp,hm.revolve_deriv hn hp,norm_partial hn,hu]
  change place i _ _ _ = _
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,← he]

theorem normal_at_other (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (i : Fin 3) (p : Plane) (hx : (family hL hw).patch L 1 i p = pole (other L)) :
    ∃ d : ℝ, 0 < d ∧
      normal ((family hL hw).patch L 1) i p = place i d (-2*d) (-2*d) := by
  let D := family hL hw
  let u := p - center L
  let t := ‖u‖
  let m := D.arc L 1 i
  let s := scale m t
  let d := deriv (scale m) t * (u 0 / t) * u 0
  let v := deriv m.R t
  let ρ := L/100
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨B,hm,hp⟩ := D.local_profile (finalActive hL) i p
  obtain ⟨ht,hdepth,he,hscale⟩ := at_diagonal hm i p hp hρ hx
  have ht' : t ∈ Ioc 0 B := ⟨ht,hp⟩
  have hsq : t^2 = u 0 ^ 2 + u 0 ^ 2 := by
    rw [show t = ‖u‖ from rfl,plane_norm]
    exact congrArg (fun q => u 0 ^ 2 + q ^ 2) he.symm
  obtain ⟨hs,hv⟩ := sphere_speed hm ht' hρ hdepth (spherical_near hL hw i ht hdepth)
  obtain ⟨hd,hr⟩ := speed_coordinates hm ht' hρ hsq hscale hs
  have hs' : 0 < s := div_pos (hm.radius_pos ht') ht
  refine ⟨s*v,mul_pos hs' hv,?_⟩
  unfold normal
  change orient i (fderiv ℝ (disk i L m) p (basis 0)) (fderiv ℝ (disk i L m) p (basis 1)) = _
  rw [partials hm i p hp ht he 0,partials hm i p hp ht he 1]
  have hb00 : basis 0 0 = 1 := rfl
  have hb01 : basis 0 1 = 0 := rfl
  have hb10 : basis 1 0 = 0 := rfl
  have hb11 : basis 1 1 = 1 := rfl
  dsimp only
  rw [hb00,hb01,hb10,hb11,mul_one,mul_zero,zero_add, hr, neg_mul,neg_neg]
  exact cross_formula i s d v hd

/-! ## Ordered signs and the labelled obstruction algebra -/

abbrev TripleSource := Fin 3 → Plane
abbrev Rows := Matrix (Fin 3) (Fin 3) ℝ

def meets (D : Family L) (p : TripleSource) (X : Pt) := ∀ i, D.patch L 1 i (p i) = X

theorem meets_iff (D : Family L) {X : Pt} : X ∈ three D ↔ ∃! p, meets D p X := by
  constructor
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩
    have h : meets D ![p,q,r] X := by
      intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
    refine ⟨_,h,?_⟩
    intro u hu
    funext i
    exact D.patch_injective (finalActive D.positive) i ((hu i).trans (h i).symm)
  · rintro ⟨p,h,_⟩
    exact ⟨⟨_,h 0⟩,⟨_,h 1⟩,⟨_,h 2⟩⟩

def rows (c : Fin 3 → ℝ) (N : Fin 3 → Pt) : Rows :=
  !![c 0 * (N 0).1, c 0 * (N 0).2.1, c 0 * (N 0).2.2;
     c 1 * (N 1).1, c 1 * (N 1).2.1, c 1 * (N 1).2.2;
     c 2 * (N 2).1, c 2 * (N 2).2.1, c 2 * (N 2).2.2]

def ordered (f : Fin 3 → Plane → Pt) (c : Fin 3 → ℝ) (p : TripleSource) : Rows :=
  rows c (fun i => normal f i (p i))

def κ (c : Fin 3 → ℝ) := c 0 * c 1 * c 2

def flip (M : Rows) := M.submatrix (Equiv.swap (0:Fin 3) 1) id

theorem det_flip (M : Rows) : (flip M).det = -M.det := by
  rw [flip,Matrix.det_permute,Equiv.Perm.sign_swap (by decide : (0:Fin 3) ≠ 1)]
  simp

theorem det_axes (c : Fin 3 → ℝ) {N : Fin 3 → Pt} (h : ∀ i, N i = place i 1 0 0) :
    (rows c N).det = κ c := by
  simp [rows,Matrix.det_fin_three,h,place,κ,mul_assoc]

theorem det_initial (c : Fin 3 → ℝ) (p : TripleSource) :
    (ordered original c p).det = κ c :=
  det_axes c (fun i => plane_normal i _)

theorem det_mark (D : Family L) {s τ : ℝ} (h : Active L s τ) (c : Fin 3 → ℝ) :
    (ordered (D.patch s τ) c (fun _ => center s)).det = κ c :=
  det_axes c (moving_normal D h)

theorem det_origin (D : Family L) (c : Fin 3 → ℝ) :
    (ordered (D.patch L 1) c (fun _ => 0)).det = κ c :=
  det_axes c (fun i => (old_normal D i).2)

theorem det_other (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (c : Fin 3 → ℝ) {p : TripleSource} (h : meets (family hL hw) p (pole (other L))) :
    ∃ d : ℝ, 0 < d ∧ (ordered ((family hL hw).patch L 1) c p).det = -d * κ c := by
  obtain ⟨d₀,h₀,e₀⟩ := normal_at_other hL hw 0 _ (h 0)
  obtain ⟨d₁,h₁,e₁⟩ := normal_at_other hL hw 1 _ (h 1)
  obtain ⟨d₂,h₂,e₂⟩ := normal_at_other hL hw 2 _ (h 2)
  refine ⟨27*d₀*d₁*d₂,by positivity,?_⟩
  simp only [ordered,rows,e₀,e₁,e₂,κ]
  simp [place,Matrix.det_fin_three]
  ring

def sgn (x : ℝ) := if x < 0 then (-1:ℝ) else if 0 < x then 1 else 0

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h,h.not_gt]
  · simp [h]
  · simp [h,h.not_gt]

theorem sgn_mul_pos {d : ℝ} (hd : 0 < d) (x : ℝ) : sgn (d*x) = sgn x := by
  have hneg : d*x < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hd : d*x < d*0 ↔ x < 0)
  simp only [sgn,hneg,mul_pos_iff_of_pos_left hd]

theorem sgn_other (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (c : Fin 3 → ℝ) {p : TripleSource} (h : meets (family hL hw) p (pole (other L))) :
    sgn (ordered ((family hL hw).patch L 1) c p).det = -sgn (κ c) := by
  obtain ⟨d,hd,hd'⟩ := det_other hL hw c h
  rw [hd',neg_mul,sgn_neg,sgn_mul_pos hd]

theorem sgn_nonzero (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0) : sgn (κ c) ≠ 0 := by
  have hk : κ c ≠ 0 := mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)
  rcases hk.lt_or_gt with h|h
  · simp [sgn,h]
  · simp [sgn,h,h.not_gt]

/-- A signed defining function on the diagonal, positive on the
outside near the fourth pole when σ = 1. It is the spherical defining
function there. Its zero locus along the full segment is checked below. -/
def side (L σ t : ℝ) := σ * (3*(t-L)^2 - (L/10000)^2)

theorem side_zero (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (ht : t ∈ Icc 0 L)
    {σ : ℝ} (hσ : σ ≠ 0) : side L σ t = 0 ↔ completed a F L ε (pole t) := by
  rw [diagonal_hit ha hL he hF ht,← crossing_iff hL ht.2,side,mul_eq_zero,
    or_iff_right hσ]
  constructor <;> intro h <;> linarith

theorem side_derivative (L σ : ℝ) :
    HasDerivAt (side L σ) (σ * (6 * (crossing L - L))) (crossing L) := by
  have h := ((((hasDerivAt_id' (crossing L)).sub_const L).pow 2).const_mul 3).sub_const
    ((L/10000)^2)
  apply (h.const_mul σ).congr_deriv
  norm_num
  ring_nf
  simp

theorem side_values (hL : 0 < L) (σ : ℝ) :
    sgn (side L σ 0) = sgn σ ∧ sgn (side L σ L) = -sgn σ ∧
    sgn (side L σ (other L)) = sgn σ := by
  unfold side
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm σ,sgn_mul_pos (by linarith [sq_pos_of_pos hL] :
      0 < 3 * (0-L)^2 - (L/10000)^2)]
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,mul_neg,sgn_neg,
      mul_comm σ,sgn_mul_pos (by positivity)]
  · rw [mul_comm σ,sgn_mul_pos (by unfold other;linarith [sq_pos_of_pos hL] :
      0 < 3 * (other L - L)^2 - (L/10000)^2)]

def contrib (d h : ℝ) : ℝ := sgn d * (if sgn h = 1 then 1 else 0)

def weight (L σ : ℝ) (O P Q : Rows) : ℝ := contrib O.det (side L σ 0) +
  contrib P.det (side L σ L) + contrib Q.det (side L σ (other L))

/-- Evaluate both relative endpoint sums directly from the three
labelled Jacobians. The second uses a transposition on the two inner
triples only. This is arithmetic of the obstruction, without a claim
about degree or a proof of existence of the swapped immersion. -/
theorem signed_check (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (c : Fin 3 → ℝ) {p : TripleSource} (h : meets (family hL hw) p (pole (other L)))
    {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) :
    let D := family hL hw
    let O := ordered (D.patch L 1) c (fun _ => 0)
    let P := ordered (D.patch L 1) c (fun _ => center L)
    let Q := ordered (D.patch L 1) c p
    weight L σ O P Q = sgn (κ c) * (if σ = -1 then 1 else 0) ∧
    weight L σ O (flip P) (flip Q) - weight L σ O P Q = 2 * σ * sgn (κ c) := by
  obtain ⟨h0,hP,hQ⟩ := side_values hL σ
  dsimp only [weight,contrib]
  rw [det_flip,det_flip,sgn_neg,sgn_neg,det_origin,det_mark _ (finalActive hL),
    sgn_other hL hw c h,h0,hP,hQ]
  rcases hσ with rfl|rfl <;> norm_num [show sgn (-1) = -1 by norm_num [sgn],
    show sgn 1 = 1 by norm_num [sgn]] <;> ring

theorem changed_weight (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) :
    let D := family hL hw
    let O := ordered (D.patch L 1) c (fun _ => 0)
    let P := ordered (D.patch L 1) c (fun _ => center L)
    ∃! p, meets D p (pole (other L)) ∧
      let Q := ordered (D.patch L 1) c p
      weight L σ O P Q = sgn (κ c) * (if σ = -1 then 1 else 0) ∧
      weight L σ O (flip P) (flip Q) ≠ weight L σ O P Q := by
  have hx : pole (other L) ∈ three (family hL hw) := by rw [three_eq hL hw]; simp
  obtain ⟨p,hp,hu⟩ := (meets_iff _).mp hx
  obtain ⟨hw1,hw2⟩ := signed_check hL hw c hp hσ
  refine ⟨p,⟨hp,hw1,?_⟩,fun q hq => hu q hq.1⟩
  have hs : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  apply sub_ne_zero.mp
  rw [hw2]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (sgn_nonzero c hc)

/-! ## The actual fourth pole and its coorientation -/

open MarkedBendBridge

def finalFourth (a : Fin 3 → ℝ) (L ε : ℝ) :=
  fourthMap a (MarkedFrame.frame a L 1) L L ε

def polarLinear (a : Fin 3 → ℝ) : Plane × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (dir a 1) +
    (MarkedFrame.straight a 1).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Plane ℝ)

theorem fourth_germ (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) :
    finalFourth a L ε =ᶠ[𝓝 (0 : Plane)] fun p =>
      (originAt L + (-(L/10000)) • dir a 1) + polarLinear a (revolve (fourth L ε) p) := by
  have hm := (fourth_verified hL he).1.profile
  have hc : ContinuousAt (fun p : Plane => (fourth L ε).w ‖p‖) 0 :=
    (hm.smooth (E:=Plane) (p:=0) (by simpa using hL.le)).continuousAt.snd
  have hn : ∀ᶠ p : Plane in 𝓝 0, (fourth L ε).w ‖p‖ < L/8 :=
    hc.eventually (gt_mem_nhds (by simp only [norm_zero,hm.pole]; positivity))
  filter_upwards [hn] with p hp
  let z := (fourth L ε).w ‖p‖ - L / 10000
  have hz : z ≤ L / 8 := by unfold z; linarith
  have ht : station L z ≤ 4 * L := by
    unfold station
    linarith [station_bound hL le_rfl]
  have hpos : position L L ε p = station L z := Shorten.move_first hL hz L
  rw [finalFourth,fourthMap,offset,hpos,inner_center a hL (Or.inr rfl) ht,
    MarkedFrame.frame_inner ha hL ht 1]
  change originAt L + z • dir a 1 + _ =
    originAt L + (-(L/10000)) • dir a 1 + ((fourth L ε).w ‖p‖ • dir a 1 + _)
  rw [show z = -(L/10000) + (fourth L ε).w ‖p‖ by unfold z; ring,add_smul]
  simp only [add_assoc]
  rfl

theorem fourth_pole (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) :
    finalFourth a L ε 0 = originAt (crossing L) ∧
      finalFourth a L ε 0 - originAt L = (-(L/10000)) • dir a 1 ∧
      ∀ v, fderiv ℝ (finalFourth a L ε) 0 v = MarkedFrame.straight a 1 v := by
  have hm := (fourth_verified hL he).1.profile
  have h := fourth_germ ha hL he
  have h0 : finalFourth a L ε 0 = originAt L + (-(L/10000)) • dir a 1 := by
    rw [h.self_of_nhds]
    have hz : revolve (fourth L ε) (0 : Plane) = 0 := by simp [revolve,hm.pole]
    dsimp only
    rw [hz,map_zero,add_zero]
  refine ⟨?_,by rw [h0,add_sub_cancel_left],?_⟩
  · rw [h0]
    ext i
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dir_end]
    change L + _ = crossing L
    unfold crossing
    ring
  · intro v
    have hd := (hm.smooth (E:=Plane) (p:=0) (by simpa using hL.le)).differentiableAt (by simp)
    have hder := ((polarLinear a).hasFDerivAt.comp 0 hd.hasFDerivAt).const_add
      (originAt L + (-(L/10000)) • dir a 1)
    simp only [Function.comp_apply] at hder
    rw [h.fderiv_eq,hder.fderiv,ContinuousLinearMap.comp_apply,hm.pole_deriv]
    change (0:ℝ) • dir a 1 + _ = _
    rw [zero_smul,zero_add]
    rfl

/-- The proper lift carries the old transverse basis and the normal
toward the old triple to the actual pole derivatives and the outward
bubble normal. Its determinant is +1 for every initial direction. -/
theorem fourth_transport (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) :
    let U := MarkedFrame.lift a 1
    MarkedFrame.det U = 1 ∧
    (∀ v, U (MarkedFrame.straight a 0 v) = fderiv ℝ (finalFourth a L ε) 0 v) ∧
    U (-dir a 0) = -dir a 1 ∧
    finalFourth a L ε 0 - originAt L = (L/10000) • U (-dir a 0) := by
  obtain ⟨_,h,h'⟩ := fourth_pole ha hL he
  have hn : MarkedFrame.lift a 1 (-dir a 0) = -dir a 1 := by
    rw [map_neg]
    exact congrArg Neg.neg (MarkedFrame.lift_axis ha 1)
  refine ⟨MarkedFrame.lift_det ha _, fun v => (MarkedFrame.lift_frame _ _ v).trans (h' v).symm,
    hn,?_⟩
  rw [h,hn,smul_neg,neg_smul]

theorem side_normal (ha : ∀ i, a i = -1 ∨ a i = 1) (L σ : ℝ) :
    HasDerivAt (side L σ)
      (2*(L/10000)*⟪σ • (-dir a 1),originAt 1⟫) (crossing L) := by
  apply (side_derivative L σ).congr_deriv
  rw [← origin_eq (s:=1) (r:=1) a (Or.inr rfl),real_inner_smul_right,real_inner_smul_left,
    inner_neg_left,real_inner_self_eq_norm_sq,dir_unit ha]
  unfold crossing
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-! ## Independence of normal lengths and of the signed defining function -/

theorem positive_rescaling (M : Rows) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    sgn (Matrix.of fun i j => v i * M i j).det = sgn M.det := by
  rw [Matrix.det_mul_column,Fin.prod_univ_three,sgn_mul_pos
    (mul_pos (mul_pos (hv 0) (hv 1)) (hv 2))]

private theorem propagate {f : ℝ → ℝ} {S : Set ℝ} {u t : ℝ}
    (hconn : IsPreconnected S) (hct : ContinuousOn f S)
    (hz : ∀ v ∈ S, f v ≠ 0) (hu : u ∈ S) (hp : 0 < f u) (ht : t ∈ S) :
    0 < f t := by
  by_contra! h
  obtain ⟨v,hv,he⟩ := hconn.intermediate_value ht hu hct (show (0:ℝ) ∈ Icc (f t) (f u)
    from ⟨h,hp.le⟩)
  exact hz v hv he

theorem one_crossing {f g : ℝ → ℝ} {c d e : ℝ} (hc : c ∈ Ioo 0 L)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hzf : ∀ u ∈ Icc 0 L, f u = 0 ↔ u = c)
    (hzg : ∀ u ∈ Icc 0 L, g u = 0 ↔ u = c)
    (hd : HasDerivAt f d c) (he : HasDerivAt g e c) (hp : 0 < d*e)
    (ht : t ∈ Icc 0 L) : sgn (f t) = sgn (g t) := by
  have hc' : c ∈ Icc 0 L := ⟨hc.1.le,hc.2.le⟩
  have hn : ∀ᶠ u in 𝓝[≠] c, 0 < (f*g) u := by
    filter_upwards [(hd.tendsto_slope.mul he.tendsto_slope).eventually (lt_mem_nhds hp),
      self_mem_nhdsWithin] with u h hu
    have hu' := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hu)
    change 0 < slope f c u * slope g c u at h
    rw [slope_def_field,slope_def_field,(hzf c hc').mpr rfl,(hzg c hc').mpr rfl,
      sub_zero,sub_zero,div_mul_div_comm,← pow_two,div_pos_iff_of_pos_right (sq_pos_of_ne_zero hu')] at h
    exact h
  by_cases htc : t = c
  · subst t
    rw [(hzf c hc').mpr rfl,(hzg c hc').mpr rfl]
  have hz (v : ℝ) (hv : v ∈ Icc 0 L) (hne : v ≠ c) : (f*g) v ≠ 0 :=
    mul_ne_zero ((hzf _ hv).not.mpr hne) ((hzg _ hv).not.mpr hne)
  have hpos : 0 < f t * g t := by
    rcases lt_or_gt_of_ne htc with h|h
    · have hevt : ∀ᶠ v in 𝓝[<] c, 0 < (f*g) v ∧ v ∈ Ico 0 c := by
        filter_upwards [hn.filter_mono (nhdsLT_le_nhdsNE c),self_mem_nhdsWithin,
          (lt_mem_nhds hc.1).filter_mono nhdsWithin_le_nhds] with v hv hv' hmu
        exact ⟨hv,hmu.le,hv'⟩
      obtain ⟨u,hu,hu'⟩ := hevt.exists
      have hs : Ico 0 c ⊆ Icc 0 L := Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hc.2.le)
      exact propagate (f:=f*g) (t:=t) isPreconnected_Ico ((hf.mul hg).mono hs)
        (fun v hv => hz v (hs hv) hv.2.ne) hu' hu ⟨ht.1,h⟩
    · have hevt : ∀ᶠ v in 𝓝[>] c, 0 < (f*g) v ∧ v ∈ Ioc c L := by
        filter_upwards [hn.filter_mono (nhdsGT_le_nhdsNE c),self_mem_nhdsWithin,
          (gt_mem_nhds hc.2).filter_mono nhdsWithin_le_nhds] with v hv hv' hmu
        exact ⟨hv,hv',hmu.le⟩
      obtain ⟨u,hu,hu'⟩ := hevt.exists
      have hs : Ioc c L ⊆ Icc 0 L := Ioc_subset_Icc_self.trans (Icc_subset_Icc hc.1.le le_rfl)
      exact propagate (f:=f*g) (t:=t) isPreconnected_Ioc ((hf.mul hg).mono hs)
        (fun v hv => hz v (hs hv) hv.1.ne') hu' hu ⟨h,ht.2⟩
  rcases mul_pos_iff.mp hpos with ⟨h,k⟩ | ⟨h,k⟩
  · simp [sgn,h,k,h.not_gt,k.not_gt]
  · simp [sgn,h,k]

/-- Every continuous side detector along OP which vanishes precisely
on the actual fourth disk and has the indicated local coorientation at
the transverse crossing gives the same signs. -/
theorem side_consistency (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F)
    {σ d : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L))
    (hz : ∀ u ∈ Icc 0 L, g u = 0 ↔ completed a F L ε (pole u))
    (hd : HasDerivAt g d (crossing L)) (hdir : d * σ < 0)
    (ht : t ∈ Icc 0 L) :
    sgn (g t) = sgn (side L σ t) := by
  have hb := crossing_bounds hL
  have hc : crossing L ∈ Ioo 0 L := ⟨(other_bounds hL).1.trans hb.1,hb.2⟩
  have hs : ContinuousOn (side L σ) (Icc 0 L) := by
    unfold side
    exact (continuous_const.mul ((continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)).sub continuous_const)).continuousOn
  refine one_crossing hc hg hs (fun u hu => (hz _ hu).trans (diagonal_hit ha hL he hF hu))
    (fun u hu => (side_zero ha hL he hF hu hσ).trans (diagonal_hit ha hL he hF hu))
    hd (side_derivative L σ) ?_ ht
  rw [← mul_assoc]
  exact mul_pos_of_neg_of_neg hdir (by linarith [hb.2])

/-- The initial fourth plane is at signed coordinate -20L. For its
normal -σv the signed height of the original triple is -20Lσ. -/
theorem initial_weight (hL : 0 < L) (c : Fin 3 → ℝ) {σ : ℝ}
    (hσ : σ = -1 ∨ σ = 1) :
    contrib (ordered original c (fun _ => 0)).det (-20*L*σ) =
    sgn (κ c) * (if σ = -1 then 1 else 0) := by
  rw [contrib,det_initial]
  have hh : sgn (-20*L*σ) = -sgn σ := by
    rw [neg_mul,neg_mul,sgn_neg,sgn_mul_pos (by positivity)]
  rw [hh]
  rcases hσ with rfl|rfl <;> norm_num [sgn]

theorem clean_assembly (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) (he : ε ∈ Ioc 0 (L/1000000))
    (hF : Normal a L F) {X : Pt} (ht : X ∈ three (family hL hw)) :
    ¬ completed a F L ε X := by
  rw [three_eq hL hw] at ht
  have hb := other_bounds hL
  have hc := crossing_bounds hL
  rcases ht with rfl|rfl|h
  · rw [diagonal_hit ha hL he hF ⟨le_rfl,hL.le⟩]
    linarith [hb.1,hc.1]
  · rw [diagonal_hit ha hL he hF ⟨hL.le,le_rfl⟩]
    exact hc.2.ne'
  · rw [mem_singleton_iff.mp h,diagonal_hit ha hL he hF ⟨hb.1.le,hb.2.le⟩]
    exact hc.1.ne

theorem twelve_actual (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hw : ∀ i, w i ∈ Ioc 0 (L/10000)) (he : ε ∈ Ioc 0 (L/1000000)) :
    (chart (family hL hw) a (MarkedFrame.frame a L 1) ε).ncard = 12 :=
  twelve ha hL hw he (MarkedFrame.frame_normal ha L 1)

end MarkedLabels
end

#print axioms MarkedLabels.count_three
#print axioms MarkedLabels.twelve
#print axioms MarkedLabels.diagonal_hit
#print axioms MarkedLabels.normal_at_other
#print axioms MarkedLabels.signed_check
#print axioms MarkedLabels.changed_weight
#print axioms MarkedLabels.fourth_transport
#print axioms MarkedLabels.side_normal
#print axioms MarkedLabels.side_consistency
#print axioms MarkedLabels.initial_weight
#print axioms MarkedLabels.clean_assembly
#print axioms MarkedLabels.twelve_actual
