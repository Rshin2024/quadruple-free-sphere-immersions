import SwitchSection
import SwitchAxial

/-!
# Pointwise exclusion at every height and during both roundings

The two complete lateral disks stay in their half-spaces. The bubble's
neck and entire return lie in the open positive quadrant. The remaining
case is on a small exact sphere. There the three ordinary sheets obey
the quadratic estimates forcing a common point to be the center.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)
open MarkedBendBridge (rearRadius rear_spherical cut_lower cut_lt_cylinder rear_bounds)
open MarkedTips (cut)

variable {L η k s τ q u v : ℝ} {p : Plane} {i : Fin 3} {Z X : Pt}

theorem lateral_out (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hi : i ≠ 2) (hp : ‖p‖ ≤ rim L) :
    0 ≤ (route L k s (slope L i s) (straight L η k i p)).2.1 := by
  let Z := straight L η k i p
  obtain ⟨hu,hq,_⟩ := straight_bounds hL he hk i hp
  rcases le_total Z.2.1 (2*L) with h|h
  · have hq' := (straight_axial hL he k i hp).1
    simp only [offset,if_neg hi,neg_zero] at hq'
    have hf := route_near hL hk hs hu h (slope L i s) Z.2.2
    change 0 ≤ (route L k s (slope L i s) (Z.1,Z.2.1,Z.2.2)).2.1
    rw [hf]
    simpa only [slope, if_neg hi, twist_zero] using hq'
  exact (show 0 ≤ 2*L by positivity).trans
    (route_far hL hk hs hu ⟨h,hq.2⟩ (slope L i s) Z.2.2).lower

theorem lateral_y (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) : (finger L η k 0 s p).2.1 ≤ 0 := by
  have h := lateral_out hL he hk hs (i:=0) (by decide) hp
  simpa [finger, travel, place, a, b] using h

theorem lateral_z (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) : (finger L η k 1 s p).2.2 ≤ 0 := by
  have h := lateral_out hL he hk hs (i:=1) (by decide) hp
  simpa [finger, travel, place, a, b] using h

theorem lateral_depth (hL : 0 < L) (he : widthOK L η) (hi : i ≠ 2)
    (hz : Section L η i Z) (hr : radialSq Z + Z.2.2^2 ≤ (L/100/64)^2) :
    64*Z.2.1^2 ≤ Z.1^2+Z.2.2^2 := by
  simp only [Section,offset,rad,if_neg hi,neg_zero,add_zero] at hz
  have hρ : 0 < L/100 := by positivity
  have hq : Z.2.1 ≤ L/100/64 := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold radialSq at hr
    linarith [sq_nonneg Z.1,sq_nonneg Z.2.2]
  have hc := cut_lower hρ he.1.le (by linarith [he.2] : η ≤ L/100/100)
  rw [hz.2,rear_spherical hρ he.1 (by linarith),Real.sq_sqrt]
  · nlinarith only [mul_le_mul_of_nonneg_right hq hz.1]
  · nlinarith only [mul_le_mul_of_nonneg_right hq hz.1,
      mul_nonneg hρ.le hz.1]

theorem lateral_y_square (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) (hX : finger L η k 0 s p = X)
    (hr : distSq s X ≤ (L/100/64)^2) :
    64*X.2.1^2 ≤ (X.1-s)^2 + X.2.2^2 := by
  have hx : distSq s (finger L η k 0 s p) ≤ (L/3)^2 := by rw [hX]; nlinarith
  obtain ⟨hz,h⟩ := finger_inner hL he hk hs hp hx
  rw [← hX,h] at hr ⊢
  rw [front_sq] at hr
  simpa [front, slope, place, a, b] using lateral_depth hL he (by decide : (0:Fin 3) ≠ 2) hz hr

theorem lateral_z_square (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) (hX : finger L η k 1 s p = X)
    (hr : distSq s X ≤ (L/100/64)^2) :
    64*X.2.2^2 ≤ (X.1-s)^2 + X.2.1^2 := by
  have hx : distSq s (finger L η k 1 s p) ≤ (L/3)^2 := by rw [hX]; nlinarith
  obtain ⟨hz,h⟩ := finger_inner hL he hk hs hp hx
  rw [← hX,h] at hr ⊢
  rw [front_sq] at hr
  simpa [front, slope, place, a, b] using lateral_depth hL he (by decide : (1:Fin 3) ≠ 2) hz hr

theorem positive_quadrant (h : |Z.2.2| < Z.2.1) :
    0 < (place 2 Z).2.1 ∧ 0 < (place 2 Z).2.2 := by
  have h0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  simp only [place,a,b,← mul_sub,← mul_add]
  exact ⟨mul_pos h0 (sub_pos.mpr ((le_abs_self _).trans_lt h)),
    mul_pos h0 (by linarith [(abs_lt.mp h).1])⟩

theorem bubble_neck (hL : 0 < L) (he : widthOK L η) (hs : |s| ≤ L)
    (hZ : Section L η 2 Z) (hq : cut (L/10000) η ≤ Z.2.1) :
    |Z.2.2| < (twist L (slope L 2 s) Z).2.1 := by
  have hδ : 0 < L/10000 := by positivity
  have hc := cut_lower hδ he.1.le (by linarith [he.2] : η ≤ L/10000/100)
  have hr : Z.1^2 + Z.2.2^2 ≤ 8*η^2 := by
    have h := hZ.2
    simp only [rad,offset,if_true,add_sub_cancel_right] at h
    exact h.trans_le (rear_bounds hδ he.1.le hq).2
  have hu : |Z.1| ≤ 3*η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Z.2.2])
    (by linarith [he.1])
  have hv : |Z.2.2| ≤ 3*η := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Z.1])
    (by linarith [he.1])
  let z := slope L 2 s * fraction L Z
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_mul,abs_of_nonneg (frac_range L Z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (frac_range L Z).2).trans (slope_bound hL hs 2)
  have h1 := mul_le_mul_of_nonneg_right (cs_lower hz) (show 0 ≤ Z.2.1 by linarith)
  have h2 : sn z * Z.1 ≤ 3*η :=
    (le_abs_self _).trans (by rw [abs_mul]; exact
      (mul_le_of_le_one_left (abs_nonneg _) (sn_le z)).trans hu)
  change _ < cs z * Z.2.1 - sn z * Z.1
  linarith [he.2]

theorem bubble_sphere (hL : 0 < L) (he : widthOK L η)
    (hz : Section L η 2 Z) (hq : Z.2.1 ≤ cut (L/10000) η) :
    radialSq Z + Z.2.2^2 = (L/10000)^2 := by
  have hδ : 0 < L/10000 := by positivity
  have hh := (cut_lt_cylinder hδ he.1).1.trans (cut_lt_cylinder hδ he.1).2
  simp only [Section,rad,offset,if_true,add_sub_cancel_right] at hz
  have hr := hz.2
  rw [rear_spherical hδ he.1 hq,Real.sq_sqrt] at hr
  · unfold radialSq
    linarith
  · exact sub_nonneg.mpr (sq_le_sq' hz.1 (hq.trans hh.le))

theorem bubble_alt (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) :
    let X := finger L η k 2 s p
    distSq s X = (L/10000)^2 ∨ (0 < X.2.1 ∧ 0 < X.2.2) := by
  let Z := straight L η k 2 p
  let z := slope L 2 s
  let Y := route L k s z Z
  obtain ⟨hu,hq,hv⟩ := straight_bounds hL he hk 2 hp
  rcases le_total Z.2.1 (2*L) with h|h
  · have hz : Section L η 2 Z := straight_section hL he hk hp
      (show Z.2.1 ≤ 6*L by linarith)
    rcases le_total Z.2.1 (cut (L/10000) η) with hcut|hcut
    · left
      have hr := bubble_sphere hL he hz hcut
      have hρ : radialSq Z ≤ (L/2)^2 := by nlinarith [sq_nonneg Z.2.2]
      change distSq s (travel L k 2 s Z) = _
      rw [travel_front hL hk hs 2 hρ,front_sq,hr]
    right
    apply positive_quadrant (Z:=Y)
    have hr : Y = ((twist L z Z).1 + slide L s (twist L z Z).2.1,(twist L z Z).2.1,Z.2.2) :=
      route_near hL hk hs hu h z Z.2.2
    rw [hr]
    change |Z.2.2| < (twist L z Z).2.1
    exact bubble_neck (Z:=Z) hL he hs hz hcut
  right
  apply positive_quadrant (Z:=Y)
  have hf : Far L Y := route_far hL hk hs hu ⟨h,hq.2⟩ z Z.2.2
  have h2 : |Y.2.2| ≤ L/5 := by rw [show Y.2.2 = Z.2.2 from rfl]; exact hv
  linarith [hf.lower]

/-- No common point of the four extended charts. This statement counts
the whole axial plane, before removing the three return disks. -/
theorem disjoint_four (D : Family L) (hL : 0 < L) (he : widthOK L η)
    {k : Fin 3 → ℝ} (hk : ∀ i, Sign (k i)) (hs : Stage L s τ)
    (X : Pt) (ha : X ∈ range (axial D s τ))
    (hf : ∀ i, ∃ p, ‖p‖ ≤ rim L ∧ finger L η (k i) i s p = X) : False := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq,hy⟩ := hf 0
  obtain ⟨r,hr,hz⟩ := hf 1
  obtain ⟨w,hw,hb⟩ := hf 2
  have h := bubble_alt hL he (hk 2) hs.bound hw
  rw [hb] at h
  rcases h with h|h
  · have hsmall : distSq s X ≤ (L/100/64)^2 := by nlinarith
    have h1 := axial_square D hs p (by rw [hp]; exact hsmall)
    rw [hp] at h1
    have h2 := lateral_y_square hL he (hk 0) hs.bound hq hy hsmall
    have h3 := lateral_z_square hL he (hk 1) hs.bound hr hz hsmall
    unfold distSq at h
    linarith only [h,h1,h2,h3,sq_pos_of_pos hL]
  have hh := lateral_y hL he (hk 0) hs.bound hq
  rw [hy] at hh
  exact h.1.not_ge hh

end WallSwitch
end
