import SwitchFinger

/-!
# Exact sections of the moving tips

In the moving ball the full parametrized disks agree in both directions
with straight tips on the indicated axes. Outside the ball, through
station 6L, the shear and rotation carry a full round stem, including
every point of every source circle.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)
open MarkedBendBridge (rearRadius rear_cylindrical cut_lt_cylinder)

variable {L η k s : ℝ} {p : Plane} {i : Fin 3} {Z X : Pt}

/-- The meridian equation in the ray coordinates, with q measured from
the moving triple. -/
def Section (L η : ℝ) (i : Fin 3) (Z : Pt) : Prop :=
  -(offset L i) ≤ Z.2.1 ∧
    Z.1^2 + Z.2.2^2 = rearRadius (rad L i) η (Z.2.1 + offset L i - rad L i)^2

theorem straight_section (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (hp : ‖p‖ ≤ rim L) (hq : (straight L η k i p).2.1 ≤ 6*L) :
    Section L η i (straight L η k i p) := by
  have h := sizes hL he i
  have hm := profile hL he i
  have ht : ‖p‖ ≤ L/10 := by
    by_contra! hh
    have h1 := hm.monotone ⟨h.jpos.le,hh.le.trans hp⟩ ⟨norm_nonneg _,hp⟩ hh.le
    have h2 : 7*L + offset L i - η ≤ (shell L η i).w (L/10) := h.cylindrical.2
    change (shell L η i).w ‖p‖ - offset L i ≤ _ at hq
    linarith [he.2]
  refine ⟨(straight_axial hL he k i hp).1,?_⟩
  have hR := straight_radial hL he hk i hp
  change (straight L η k i p).1^2 + (straight L η k i p).2.2^2 = _ at hR
  rw [hR]
  change _ = rearRadius _ _ ((shell L η i).w ‖p‖ - offset L i + offset L i - _) ^ 2
  rw [sub_add_cancel]
  exact congrArg (fun x : ℝ => x^2) (h.rear ⟨norm_nonneg _,ht⟩)

theorem straight_onto (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (hZ : Section L η i Z) (hq : Z.2.1 ≤ 6*L) :
    ∃ p, ‖p‖ < rim L ∧ straight L η k i p = Z := by
  have h := sizes hL he i
  obtain ⟨t,ht,hw⟩ := h.reaches (w:=Z.2.1 + offset L i)
    ⟨by linarith [hZ.1],by linarith [he.2]⟩
  have ht' : t < rim L := ht.2.trans_lt (by unfold rim; linarith)
  let v := vec (k*Z.1,Z.2.2)
  have hv : ‖v‖^2 = (shell L η i).R t ^ 2 := by
    rw [plane_norm]
    simp only [v,vec_zero,vec_one,mul_pow,hk.sq,one_mul,hZ.2,shell,h.rear ht,hw]
  obtain ⟨p,hp,hp'⟩ := revolve_surjective_fiber (profile hL he i) ⟨ht.1,ht'.le⟩ v hv
  refine ⟨p,hp.trans_lt ht',?_⟩
  rw [straight,hp']
  change (k*v 0, (shell L η i).w t - offset L i, v 1) = Z
  simp [v,shell,hw,hk.mul]

theorem straight_iff (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (hq : Z.2.1 ≤ 6*L) :
    (∃ p, ‖p‖ < rim L ∧ straight L η k i p = Z) ↔ Section L η i Z := by
  refine ⟨?_,fun h => straight_onto hL he hk h hq⟩
  rintro ⟨p,hp,rfl⟩
  exact straight_section hL he hk hp.le hq

theorem cylinder_iff (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (hq : Z.2.1 ∈ Icc (L/20) (6*L)) :
    (∃ p, ‖p‖ < rim L ∧ straight L η k i p = Z) ↔ Z.1^2 + Z.2.2^2 = η^2 := by
  have hr : rad L i ≤ L/100 := by unfold rad; split <;> linarith
  have ho : 0 ≤ offset L i := by unfold offset; split <;> linarith
  have h := sizes hL he i
  have hc := (cut_lt_cylinder h.pos he.1).2
  rw [straight_iff hL he hk i hq.2,Section,rear_cylindrical h.pos he.1
    (by linarith [hq.1]), and_iff_right (by linarith [hq.1])]

theorem stem_iff (hL : 0 < L) (he : widthOK L η) (hk : Sign k)
    (i : Fin 3) (s : ℝ) (hq : Z.2.1 ∈ Icc (L/20) (6*L)) :
    (∃ p, ‖p‖ < rim L ∧ finger L η k i s p = travel L k i s Z) ↔
      Z.1^2 + Z.2.2^2 = η^2 := by
  rw [← cylinder_iff hL he hk i hq]
  exact exists_congr (fun p => and_congr_right fun _ => (travel_chart k L s i).inj.eq_iff)

/-- The rigid motion taking the inner model to its moving tip. -/
def front (L : ℝ) (i : Fin 3) (s : ℝ) (Z : Pt) : Pt :=
  let R := spin (slope L i s) Z
  place i (R.1+s,R.2.1,Z.2.2)

theorem front_sq (L : ℝ) (i : Fin 3) (s : ℝ) (Z : Pt) :
    distSq s (front L i s Z) = radialSq Z + Z.2.2^2 := by
  simp only [front,placed_sq]
  simp only [distSq,add_sub_cancel_right]
  exact congrArg (fun q : ℝ => q+Z.2.2^2) (spin_sq (slope L i s) Z)

theorem travel_front (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hr : radialSq Z ≤ (L/2)^2) :
    travel L k i s Z = front L i s Z := by
  rw [travel,route_front hL hk hs hr]; rfl

theorem finger_inner (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (hp : ‖p‖ ≤ rim L) (hx : distSq s (finger L η k i s p) ≤ (L/3)^2) :
    let Z := straight L η k i p
    Section L η i Z ∧ finger L η k i s p = front L i s Z := by
  let Z := straight L η k i p
  let z := slope L i s
  let R := twist L z Z
  let Y := route L k s z Z
  obtain ⟨hu,hq,_⟩ := straight_bounds hL he hk i hp
  change distSq s (place i Y) ≤ _ at hx
  rw [placed_sq,distSq] at hx
  have hq' : |Y.2.1| ≤ L/3 := abs_le_of_sq_le_sq
    (by linarith [sq_nonneg (Y.1-s),sq_nonneg Y.2.2]) (by positivity)
  have hq2 : Z.2.1 ≤ 2*L := by
    by_contra! h
    have hF : Far L Y := route_far hL hk hs hu ⟨h.le,hq.2⟩ z Z.2.2
    linarith [hF.lower,(abs_le.mp hq').2]
  have hY : Y = (R.1 + slide L s R.2.1,R.2.1,Z.2.2) :=
    route_near hL hk hs hu hq2 z Z.2.2
  have hr : R.2.1 ≤ L := by
    rw [hY] at hq'
    change |R.2.1| ≤ _ at hq'
    linarith [(abs_le.mp hq').2]
  have hr' : radialSq Z ≤ (L/2)^2 := by
    rw [hY,slide_first hL hr] at hx
    simp only [add_sub_cancel_right] at hx
    rw [← twist_sq L z Z]
    change R.1^2 + R.2.1^2 ≤ _
    nlinarith only [hx,sq_nonneg Z.2.2,sq_nonneg L]
  exact ⟨straight_section hL he hk hp (show Z.2.1 ≤ 6*L by linarith), travel_front hL hk hs i hr'⟩

/-- Two-sided equality of images in the entire insertion ball. -/
theorem finger_iff (hL : 0 < L) (he : widthOK L η) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hx : distSq s X ≤ (L/3)^2) :
    (∃ p, ‖p‖ < rim L ∧ finger L η k i s p = X) ↔
    (∃ Z, Section L η i Z ∧ front L i s Z = X) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    have h := finger_inner hL he hk hs hp.le hx
    exact ⟨_,h.1,h.2.symm⟩
  rintro ⟨Z,hz,rfl⟩
  rw [front_sq] at hx
  have hr : radialSq Z ≤ (L/2)^2 := by nlinarith [sq_nonneg Z.2.2]
  have hq : Z.2.1 ≤ 6*L := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold radialSq at hr
    nlinarith [sq_nonneg Z.1]
  obtain ⟨p,hp,h⟩ := straight_onto hL he hk hz hq
  exact ⟨p,hp,by rw [finger,h,travel_front hL hk hs i hr]⟩

end WallSwitch
end
