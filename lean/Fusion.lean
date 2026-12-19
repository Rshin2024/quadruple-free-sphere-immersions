import FullTube
import DiskBridge
import BendBridge

/-!
# Joining the actual four disks

The fourth disk is a moving-height round meridian bent by a normal frame.
In addition to the piecewise tests we use a single scalar test: a common
point of the three retained disks must be in the moving cube. If a point
of the fourth disk is in this cube, it is on the back end of the initial
ray within the isolation radius, but it is not the pole. This proof needs
only upper bounds on the convex blends, and works for any positive widths
in the specified ranges. No assumption of disjoint images is used.
-/
noncomputable section
open Set Metric Filter
open MarkedProfile MarkedDisks MarkedBend
open scoped ContDiff Topology RealInnerProductSpace
namespace FourDisk

abbrev Space := Step.Space
variable {a : Fin 3 → ℝ} {L ε j s r t τ : ℝ}
variable {m : Meridian} {p : Plane}

structure EndData (L ε j : ℝ) (m : Meridian) : Prop where
  scale : 0 < L
  thin : ε ≤ L / 1000000
  round : RoundEnd m (L/10000) ε j L
  elbow : 19 * L + L/10000 ≤ m.w j
  depth : m.w L = 20 * L + L/10000

structure Slide (L s : ℝ) (h : ℝ → ℝ) : Prop where
  mono : StrictMono h
  height : s ∈ Icc 0 L
  back : ∀ t ≤ 0, h t = Real.sqrt 3 * s + t
  front : ∀ t ≥ 3*L, h t = t

structure FrameAt (a : Fin 3 → ℝ) (L r : ℝ) where
  value : ℝ → Plane →ₗᵢ[ℝ] Space
  perp : ∀ t u, ⟪value t u, deriv (improved a L r) t⟫ = 0

variable {h : ℝ → ℝ} (fr : FrameAt a L r)

def pos (m : Meridian) (L : ℝ) (p : Plane) := m.w ‖p‖ - L/10000

def off (h : ℝ → ℝ) (m : Meridian) (p : Plane) :=
  fr.value (h (pos m L p)) (revolve m p).1

def mapDisk (h : ℝ → ℝ) (m : Meridian) (p : Plane) :=
  improved a L r (h (pos m L p)) + off fr h m p

theorem EndData.lower (hm : EndData L ε j m) (hp : ‖p‖ ≤ L) :
    -(L/10000) ≤ pos m L p := by
  unfold pos
  linarith [hm.round.profile.depth_nonneg ⟨norm_nonneg _,hp⟩]

theorem EndData.radius (hm : EndData L ε j m) (hp : ‖p‖ ≤ L) :
    ‖(revolve m p).1‖ ≤ L := by
  rw [hm.round.profile.image_radius hp]
  rcases (norm_nonneg p).eq_or_lt with h|h
  · rw [← h, hm.round.profile.radius_zero]; exact hm.scale.le
  rcases hp.eq_or_lt with k|k
  · rw [k,hm.round.rim.self_of_nhds.1]
  exact (hm.round.bounds ⟨h,k⟩).2.le

theorem EndData.thinner (hm : EndData L ε j m) (hp : ‖p‖ ≤ L)
    (ht : h (pos m L p) ≤ 10*L) (hh : Slide L s h) :
    ‖(revolve m p).1‖ ≤ L/10000 := by
  have hL := hm.scale
  have hb : ‖p‖ < j := by
    by_contra! hn
    have hge := hm.round.monotone ⟨hm.round.join.1.le, hm.round.join.2.le⟩ ⟨norm_nonneg p,hp⟩ hn
    have hbig : 19*L ≤ pos m L p := by unfold pos; linarith [hm.elbow]
    rw [hh.front _ (by linarith)] at ht
    linarith
  rw [hm.round.profile.image_radius hp]
  rcases (norm_nonneg p).eq_or_lt with h0|h0
  · rw [← h0, hm.round.profile.radius_zero]; positivity
  rcases hm.round.before _ ⟨h0,hb⟩ with he | ⟨_,c,hc,he⟩
  · linarith [hm.thin]
  have hmax : Real.sqrt (2 * (L / 10000) * m.w ‖p‖ - m.w ‖p‖ ^ 2) ≤ L/10000 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (m.w ‖p‖-L/10000)]⟩
  rw [he, mix]
  have hv : ε ≤ L/10000 := by linarith [hm.thin]
  linarith only [mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hc.2),
    mul_le_mul_of_nonneg_left hv hc.1]

theorem slide_lower (hm : EndData L ε j m) (hp : ‖p‖ ≤ L)
    (hh : Slide L s h) : -(L/10000) ≤ h (pos m L p) := by
  have h0 := hm.scale
  have hu := hh.mono.monotone (hm.lower hp)
  rw [hh.back _ (by linarith)] at hu
  linarith [mul_nonneg (Real.sqrt_nonneg 3) hh.height.1]

theorem allowed (hm : EndData L ε j m) (hp : ‖p‖ ≤ L) (hh : Slide L s h) :
    EntireStem.Allowed a L r (h (pos m L p)) (off fr h m p) := by
  refine ⟨slide_lower hm hp hh, ?_,?_,fr.perp _ _⟩
  · rw [off,LinearIsometry.norm_map]; exact hm.radius hp
  · intro ht
    rw [off,LinearIsometry.norm_map]; exact hm.thinner hp ht hh

theorem injective (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hm : EndData L ε j m) (hh : Slide L s h) :
    InjOn (mapDisk fr h m) (closedBall 0 L) := by
  intro p hp p' hp' eq
  have hp1 := mem_closedBall_zero_iff.mp hp
  have hp2 := mem_closedBall_zero_iff.mp hp'
  obtain ⟨hs,ho⟩ := EntireStem.inj ha hm.scale hr (allowed fr hm hp1 hh)
    (allowed fr hm hp2 hh) eq
  apply hm.round.profile.disk_injective hp hp'
  apply Prod.ext
  · unfold off at ho
    rw [hs] at ho
    exact (fr.value _).injective ho
  · exact sub_left_inj.mp (hh.mono.injective hs)

theorem nonzero_radius_at_zero (hm : EndData L ε j m) (hp : ‖p‖ ≤ L)
    (hz : pos m L p = 0) : (revolve m p).1 ≠ 0 := by
  have hp' : p ≠ 0 := by
    intro he
    rw [pos,he,norm_zero,hm.round.profile.pole] at hz
    linarith [hm.scale]
  apply norm_pos_iff.mp
  rw [hm.round.profile.image_radius hp]
  exact hm.round.profile.radius_pos ⟨norm_pos_iff.mpr hp',hp⟩

theorem no_center (ha : ∀ i, a i = -1 ∨ a i = 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hm : EndData L ε j m) (hp : ‖p‖ ≤ L) :
    mapDisk fr id m p ≠ 0 := by
  have hh : Slide L 0 id := ⟨strictMono_id, ⟨le_rfl,hm.scale.le⟩,
    by intros; simp, by intros; rfl⟩
  apply EntireStem.misses_zero ha hm.scale hr (allowed fr hm hp hh)
  intro hz h0
  exact nonzero_radius_at_zero hm hp hz ((fr.value _).injective (h0.trans (map_zero _).symm))

def coords (X : Space) : FixedFoot.Point := (X 0, X 1, X 2)

theorem coords_injective : Function.Injective coords := by
  intro X Y h
  have hx := (Prod.mk.inj h).1
  obtain ⟨hy,hz⟩ := Prod.mk.inj (Prod.mk.inj h).2
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem sq_formula (X : Space) : normSq (coords X) = ‖X‖^2 := by
  simp [coords, normSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

structure Front (a : Fin 3 → ℝ) (L s : ℝ) (X : Space) : Prop where
  axial : ∃ q n, EntireStem.Allowed a L 1 q n ∧ X = improved a L 1 q + n ∧
    (q ≤ Real.sqrt 3 * s → -(L/10000) ≤ q - Real.sqrt 3 * s)
  miss : X ≠ MarkedBendBridge.originAt s

theorem front (fr' : FrameAt a L 1) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hm : EndData L ε j m) (hh : Slide L s h) (hp : ‖p‖ ≤ L) :
    Front a L s (mapDisk fr' h m p) := by
  have hL := hm.scale
  have hs := hh.height
  have he : h 0 = Real.sqrt 3 * s := by rw [hh.back _ le_rfl, add_zero]
  have hx := allowed fr' hm hp hh
  constructor
  · refine ⟨_,_,hx,rfl, fun hq => ?_⟩
    have h0 : pos m L p ≤ 0 := hh.mono.le_iff_le.mp (hq.trans_eq he.symm)
    rw [hh.back _ h0]
    linarith [hm.lower hp]
  · intro h0
    have hq : Real.sqrt 3 * s < 2 * L := MarkedBendBridge.station_bound hL hs.2
    have hw : EntireStem.Allowed a L 1 (Real.sqrt 3 * s) 0 := by
      refine ⟨by linarith [mul_nonneg (Real.sqrt_nonneg 3) hs.1],
        by simpa using hL.le, ?_,by simp⟩
      intro; rw [norm_zero]; positivity
    have hyd : MarkedBendBridge.originAt s = improved a L 1 (Real.sqrt 3 * s)+0 := by
      rw [add_zero,improved,Cutoff.admissible.inner a hL (by linarith)]
      exact (MarkedBendBridge.origin_eq a (Or.inr rfl)).symm
    obtain ⟨h1,h2⟩ := EntireStem.inj ha hL (right_mem_Icc.mpr zero_le_one) hx hw (h0.trans hyd)
    have h3 := hh.mono.injective (h1.trans he.symm)
    exact nonzero_radius_at_zero hm hp h3
      ((fr'.value _).injective (h2.trans (map_zero _).symm))

open MarkedBendBridge

theorem box (D : Family L) (ht : Active L s τ) {X : Space}
    (hi : ∀ i, coords X ∈ range (D.patch s τ i)) :
    (∀ i, X i ∈ Icc 0 s) ∧ ‖X‖ ≤ 2*L := by
  have h (i : Fin 3) : FixedFoot.Covers L s 0
      (D.relation s τ 0) (D.relation s τ 1) (D.relation s τ 2)
      (X 0) (X 1) (X 2) i.castSucc := by
    obtain ⟨p,hp⟩ := hi i
    have H := D.incidence ht i p 0
    rw [hp] at H
    exact H
  have hp := D.positive
  have hr : 0 < L/100 := by linarith
  have h0 : X 0 ∈ Icc 0 s :=
    (D.motion ht 0).box hr (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h 0)
  have h1 : X 1 ∈ Icc 0 s :=
    (D.motion ht 1).box hr (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h 1)
  have h2 : X 2 ∈ Icc 0 s :=
    (D.motion ht 2).box hr (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h 2)
  have all : ∀ i, X i ∈ Icc 0 s := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨all,?_⟩
  have H (i) : X i ^ 2 ≤ L ^ 2 := (sq_le_sq₀ (all i).1 hp.le).mpr
    ((all i).2.trans ht.height.2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← sq_formula]
  unfold normSq coords
  dsimp
  nlinarith only [H 0, H 1, H 2, sq_nonneg L]

theorem not_triple (ha : ∀ i, a i = -1 ∨ a i = 1) (D : Family L)
    (ht : Active L s τ) {X : Space} (hx : Front a L s X) :
    ¬ ∀ i, coords X ∈ range (D.patch s τ i) := by
  intro hi
  have hL := D.positive
  obtain ⟨bounds,hn⟩ := box D ht hi
  obtain ⟨⟨q,n,hq,he,hback⟩,hmiss⟩ := hx
  have hc : q ≤ 3*L := by
    have h := norm_sub_le X n
    rw [he,add_sub_cancel_right, EntireStem.raynorm ha] at h
    rw [he] at hn
    linarith only [h,hn,hq.radius,le_abs_self q]
  let d := q - Real.sqrt 3 * s
  have H : station s d = q := by unfold station d; ring
  have hnormal : ⟪n, deriv (improved a L 1) (station s d)⟫ = 0 :=
    H.symm ▸ hq.perpendicular
  have hgeo := inner_geometry ha hL (Or.inr (rfl : (1:ℝ)=1)) (s:=s) (q:=d)
    (by rw [H];linarith) hnormal
  dsimp only at hgeo; rw [H,← he,final_projection] at hgeo
  have hd : d ≤ 0 := by
    rw [← hgeo.2]
    unfold MarkedTips.diagProj originAt
    simp only [PiLp.sub_apply]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith only [(bounds 0).2,(bounds 1).2,(bounds 2).2]
  have hdl : -(L/10000) ≤ d := hback (sub_nonpos.mp hd)
  have hd2 : d^2 ≤ (L/10000)^2 := sq_le_sq' hdl (by linarith)
  have hnorm := (sq_le_sq₀ (norm_nonneg n) (show 0 ≤ L/10000 by positivity)).mpr
    (hq.thin (by linarith))
  have hsmall : normSq (coords (X - originAt s)) ≤ (L/100/64)^2 := by
    rw [sq_formula,hgeo.1]
    nlinarith only [hd2,hnorm,sq_nonneg L]
  exact hmiss (coords_injective
    ((D.isolated ht (x:=X 0) (y:=X 1) (z:=X 2) hsmall).mp hi))

abbrev Patch (L : ℝ) := ↥(closedBall (0:Plane) L)
def fourth (h : ℝ → ℝ) (m : Meridian) (p : Patch L) :=
  coords (mapDisk fr h m p.val)

theorem distinct (ha : ∀ i, a i = -1 ∨ a i = 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hm : EndData L ε j m) (hh : Slide L s h) :
    Function.Injective (fourth fr h m) := by
  intro x y he
  exact Subtype.ext (injective fr ha hr hm hh x.property y.property (coords_injective he))

theorem four_imp {A : Type*} {g : A → FixedFoot.Point}
    (D : Family L) (ht : Active L s τ) (hi : Function.Injective g)
    (pts : Fin 4 → Source A) (hdiff : Function.Injective pts) (X : FixedFoot.Point)
    (he : ∀ i, D.union s τ g (pts i) = X) :
    (∃ x, g x = X) ∧ (∀ i, X ∈ range (D.patch s τ i)) := by
  have h1 : Function.Injective (label ∘ pts) := by
    intro i j h
    exact hdiff (D.same_sheet ht hi (pts i) (pts j) h ((he i).trans (he j).symm))
  have all : ∀ j, ∃ x, label x = j ∧ D.union s τ g x = X := by
    intro j
    obtain ⟨i,k⟩ := Finite.surjective_of_injective h1 j
    exact ⟨pts i,k,he i⟩
  constructor
  · obtain ⟨⟨i,p⟩|p,hi,hx⟩ := all (Fin.last 3)
    · exact (Fin.castSucc_ne_last i hi).elim
    · exact ⟨p,hx⟩
  · intro i
    obtain ⟨⟨k,p⟩|p,hi,hx⟩ := all i.castSucc
    · have hki := Fin.castSucc_injective 3 (show k.castSucc=i.castSucc from hi)
      subst k
      exact ⟨p,hx⟩
    · exact (Fin.castSucc_ne_last i hi.symm).elim

theorem at_zero (D : Family L) (τ : ℝ) (ht : Active L s τ) {X : Space}
    (h0 : s = 0) (hi : ∀ i, coords X ∈ range (D.patch s τ i)) :
    X = 0 := by
  have b := (box D ht hi).1
  ext i
  exact le_antisymm ((b i).2.trans_eq h0) (b i).1

theorem bending (D : Family L) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hm : EndData L ε j m)
    (pts : Fin 4 → Source (Patch L)) (hdiff : Function.Injective pts)
    (X : FixedFoot.Point) :
    ¬ ∀ i, D.union 0 0 (fourth fr id m) (pts i) = X := by
  intro he
  have hh : Slide L 0 id := ⟨strictMono_id, ⟨le_rfl,hm.scale.le⟩,
    by intros; simp, by intros; rfl⟩
  have ht := moving (left_mem_Icc.mpr hm.scale.le)
  obtain ⟨⟨p,hp⟩,hi⟩ :=
    four_imp D ht (distinct fr ha hr hm hh) pts hdiff X he
  rw [← hp] at hi
  exact no_center fr ha hr hm (mem_closedBall_zero_iff.mp p.property)
    (at_zero D 0 ht (X:=mapDisk fr id m p.val) rfl hi)

theorem pulling (fr' : FrameAt a L 1) (D : Family L) (ha : ∀ i, a i = -1 ∨ a i = 1)
    (ht : Active L s τ) (hm : EndData L ε j m) (hh : Slide L s h)
    (pts : Fin 4 → Source (Patch L)) (hdiff : Function.Injective pts)
    (X : FixedFoot.Point) :
    ¬ ∀ i, D.union s τ (fourth fr' h m) (pts i) = X := by
  intro he
  obtain ⟨⟨p,hp⟩,hi⟩ :=
    four_imp D ht (distinct fr' ha (right_mem_Icc.mpr zero_le_one) hm hh) pts hdiff X he
  rw [← hp] at hi
  exact not_triple ha D ht (front fr' ha hm hh (mem_closedBall_zero_iff.mp p.property)) hi

theorem concrete_slide (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    Slide L s (Shorten.move L s) := by
  refine ⟨Shorten.move_strict hL hs,hs,?_,?_⟩
  · intro t h
    exact Shorten.move_first hL (by linarith) s
  · intro t h
    exact Shorten.move_last hL (by linarith) s

end FourDisk
end

#print axioms FourDisk.bending
#print axioms FourDisk.pulling
#print axioms FourDisk.concrete_slide
