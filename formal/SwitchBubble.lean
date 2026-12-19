import SwitchTips
import SwitchSigns

/-!
# The terminal bubble

The transformed axial projection is exactly the projection onto the
positive diagonal of the insertion frame. Both implications below include
the trimmed neck and the whole cylinder in the insertion ball.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)
open MarkedRound (hits)
open MarkedTips (sqLen diagProj coord cut BubblePatch)
open MarkedBendBridge (rearRadius rear_spherical rear_bounds cut_mul cut_lt_cylinder)

variable {L η s e x y z : ℝ} {i : Fin 3} {k : Signs} {X Z : Pt}

theorem place_unplace (i : Fin 3) (X : Pt) : place i (unplace i X) = X :=
  Prod.ext rfl (Prod.ext
    (congrArg (fun p : Plane => p 0) (turn_back i (vec (X.2.1,X.2.2))))
    (congrArg (fun p : Plane => p 1) (turn_back i (vec (X.2.1,X.2.2)))))

def undoFront (L : ℝ) (i : Fin 3) (s : ℝ) (X : Pt) : Pt :=
  let V := unplace i X
  spin (-slope L i s) (V.1-s,V.2)

theorem undo_front (L : ℝ) (i : Fin 3) (s : ℝ) (Z : Pt) :
    undoFront L i s (front L i s Z) = Z := by
  have h (V : Pt) : unplace i (place i V) = V :=
    (place_chart i).inj (place_unplace i (place i V))
  simp only [undoFront,front,h,add_sub_cancel_right]
  exact unspin (slope L i s) Z

theorem front_undo (L : ℝ) (i : Fin 3) (s : ℝ) (X : Pt) :
    front L i s (undoFront L i s X) = X := by
  have h (z : ℝ) (V : Pt) : spin z (spin (-z) V) = V := by
    simpa only [neg_neg] using unspin (-z) V
  simp only [undoFront,front,h,sub_add_cancel]
  exact place_unplace i X

theorem undo_projection (hL : 0 < L) (ha : Sign e) (x y z : ℝ) :
    (undoFront L 2 (e*L) (framed L e x y z)).2.1 = diagProj x y z := by
  have hd : den e = Real.sqrt 3 := by rw [den,ha.sq]; norm_num
  simp only [undoFront,unplace,framed,spin,slope_end hL,cs_neg,sn_neg,
    a,b,add_sub_cancel_left,diagProj]
  simp only [cs,sn,hd]
  have h1 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  linear_combination x * ha.sq

theorem undo_radial (hL : 0 < L) (ha : Sign e) (x y z : ℝ) :
    let V := undoFront L 2 (e*L) (framed L e x y z)
    V.1^2 + V.2.2^2 = sqLen x y z - diagProj x y z ^ 2 := by
  let V := undoFront L 2 (e*L) (framed L e x y z)
  have hh := front_sq L 2 (e*L) V
  have hV : front L 2 (e*L) V = framed L e x y z := front_undo _ _ _ _
  have hq : V.2.1 = diagProj x y z := undo_projection hL ha _ _ _
  rw [hV,framed_dist ha,radialSq,hq] at hh
  change V.1^2 + V.2.2^2 = _
  linarith

def bubble (L η x y z : ℝ) : Prop :=
  -(L/10000) ≤ diagProj x y z ∧
  sqLen x y z - diagProj x y z ^ 2 = rearRadius (L/10000) η (diagProj x y z)^2

theorem end_bubble (D : Family L) (he : widthOK L η) (hk : Good k) (ha : Sign e)
    (hx : sqLen x y z ≤ (L/3)^2) :
    hits (labelAt L) (joined D η k (e*L) 1) (framed L e x y z) 3 ↔
      bubble L η x y z := by
  let V := undoFront L 2 (e*L) (framed L e x y z)
  have hr : V.1^2 + V.2.2^2 = sqLen x y z - diagProj x y z^2 :=
    undo_radial D.positive ha _ _ _
  have hq : V.2.1 = diagProj x y z := undo_projection D.positive ha _ _ _
  have hh : Section L η 2 V ↔ bubble L η x y z := by
    simp only [Section,rad,offset,if_true,add_sub_cancel_right,hq,hr,bubble]
  rw [show (3:Fin 4) = (2:Fin 3).succ from rfl,hit_front D he hk (stage_end D.positive ha).bound
    2 1 (by rw [framed_dist ha]; exact hx),← hh]
  constructor
  · rintro ⟨Z,hZ,hf⟩
    have h : V = Z := by unfold V; rw [← hf,undo_front]
    exact h.symm ▸ hZ
  exact fun h => ⟨V,h,front_undo _ _ _ _⟩

theorem diag_le (x y z : ℝ) : diagProj x y z ^ 2 ≤ sqLen x y z := by
  apply sub_nonneg.mp
  rw [← MarkedTips.diag_perpendicular_sq,sqLen]
  positivity

theorem diagonal_clear (hL : 0 < L) (he : widthOK L η)
    (hq : cut (L/10000) η ≤ diagProj x y z)
    (hr : sqLen x y z - diagProj x y z ^ 2 ≤ 8*η^2) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  have hδ : 0 < L/10000 := by positivity
  let q := diagProj x y z
  have h1 : L/10000 * q ≥ (L/10000)^2 - 4*η^2 := by
    rw [← cut_mul hδ]
    exact mul_le_mul_of_nonneg_left hq hδ.le
  have h2 : 100*η ≤ L/10000 := by linarith [he.2]
  have aux (w : ℝ) (h : (w - coord q)^2 ≤ 8*η^2) : 0 < w := by
    have hj := MarkedClearance.exit_clearance hδ he.1.le h2 h1 h
    unfold coord at hj
    linarith
  rw [← MarkedTips.diag_perpendicular_sq,sqLen] at hr
  have hx := sq_nonneg (x-coord q)
  have hy := sq_nonneg (y-coord q)
  have hz := sq_nonneg (z-coord q)
  exact ⟨aux x (by linarith), aux y (by linarith), aux z (by linarith)⟩

theorem bubble_good (hL : 0 < L) (he : widthOK L η) :
    BubblePatch (L/10000) (bubble L η) := by
  intro x y z h
  have hδ : 0 < L/10000 := by positivity
  have hneg : ¬ (0 < x ∧ 0 < y ∧ 0 < z) := by
    rintro ⟨h1,h2,h3⟩
    rcases h with h|h|h <;> linarith
  let q := diagProj x y z
  have hc := (cut_lt_cylinder hδ he.1).1.trans (cut_lt_cylinder hδ he.1).2
  constructor
  · rintro ⟨hlo,hr⟩
    rcases le_total (cut (L/10000) η) q with hq|hq
    · exact (hneg (diagonal_clear hL he hq (hr.trans_le (rear_bounds hδ he.1.le hq).2))).elim
    rw [rear_spherical hδ he.1 hq, Real.sq_sqrt
      (sub_nonneg.mpr (sq_le_sq' hlo (hq.trans hc.le)))] at hr
    unfold MarkedTips.Bubble; linarith
  intro hb
  have hq : q^2 ≤ (L/10000)^2 := (diag_le x y z).trans_eq hb
  have hq' : q ≤ cut (L/10000) η := by
    by_contra! ht
    have hh := mul_le_mul_of_nonneg_left ht.le hδ.le
    rw [cut_mul hδ] at hh
    apply hneg
    apply diagonal_clear hL he ht.le
    change sqLen x y z = _ at hb
    nlinarith only [hb,hh,sq_nonneg (L/10000-q)]
  refine ⟨(abs_le.mp (abs_le_of_sq_le_sq hq hδ.le)).1,?_⟩
  change sqLen x y z = _ at hb
  rw [rear_spherical hδ he.1 hq',Real.sq_sqrt (sub_nonneg.mpr hq),hb]

end WallSwitch
end
