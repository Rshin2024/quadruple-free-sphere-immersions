import RelativeObstruction

/-!
# Separation of the rotating connections

On the whole shell between radii L/3 and 2L/3 each retained disk
is cylindrical with radius η. The fourth disk has all coordinates
strictly above L there. A rotation of the first pair preserves their
joint projection on (1,1,0). The projection separates them from the
two stationary connections at every angle.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks MarkedProfile
open MarkedBendBridge MarkedBend MarkedBendBridge.Shorten
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology Real RealInnerProductSpace
namespace SphereQ.Relative.Model

def Shell (L : ℝ) (x : Pt) := normSq (x - pole L) ∈ Icc ((L/3)^2) ((2*L/3)^2)

def shaft (L η : ℝ) (i : Fin 3) (x : Pt) :=
  ∃ (w : ℝ) (v : Plane), L/4 < w ∧ ‖v‖ = η ∧ x = pole L + frame i (v,w)

def forward (L : ℝ) (x : Pt) := L < x.1 ∧ L < x.2.1 ∧ L < x.2.2

variable {L η θ : ℝ} {a : Fin 3 → ℝ} {x : Pt} {p q : Plane} {i : Fin 3}

theorem frame_length (i : Fin 3) (z : Plane × ℝ) :
    normSq (frame i z) = z.2^2 + ‖z.1‖^2 := by
  change normSq (place i (-z.2) (z.1 0) (z.1 1)) = _
  rw [normSq_place,plane_norm,neg_sq,add_assoc]

theorem ordinary_shell (hL : 0 < L) (he : widthOK L η) (hx : Shell L (tips L η i p)) :
    shaft L η i (tips L η i p) := by
  let m := MarkedRound.model (L/100) η (L/10) L
  let u := p - center L
  let w := m.w ‖u‖
  let v := (revolve m u).1
  have hM : MarkedRound.Sizes (L/100) η (L/10) L (2*(L/10)) :=
    MarkedRound.retained_sizes hL (ChartMovie.fine he i)
  have heq : tips L η i p = pole L + frame i (v,w) := rfl
  rw [Shell,heq,add_sub_cancel_left,frame_length] at hx
  change w^2 + ‖v‖^2 ∈ Icc ((L/3)^2) ((2*L/3)^2) at hx
  have hw : w < L-η := by
    have hl : w ≤ 2*L/3 := le_of_sq_le_sq
      (by linarith [hx.2,sq_nonneg ‖v‖]) (by positivity)
    linarith [he.2]
  have hr : ‖u‖ < L/10 := by
    by_contra! h
    rcases le_total ‖u‖ (2*(L/10)) with ht|ht
    · exact hw.not_ge (hM.cylindrical.2.trans
        (hM.round.monotone ⟨hM.jpos.le,h.trans ht⟩ ⟨norm_nonneg _,ht⟩ h))
    have hm : w = L := (hM.flat (hM.rim.le.trans ht)).2
    linarith [he.1]
  have hs := hr.le.trans hM.round.join.2.le
  have hn : 0 ≤ w := hM.round.profile.depth_nonneg ⟨norm_nonneg u,hs⟩
  have hv : ‖v‖ = rearRadius (L/100) η (w-L/100) :=
    (hM.round.profile.image_radius hs).trans (hM.rear ⟨norm_nonneg _,hr.le⟩)
  have hρ : 0 < L/100 := by positivity
  have hm : L/4 < w := by
    have hb := MarkedRound.rear_bound hρ (η := η) ⟨he.1.le,by linarith [he.2]⟩ (w-L/100)
    rw [← hv] at hb
    by_contra! hw'
    linarith [hx.1,(sq_le_sq₀ hn (by positivity : 0 ≤ L/4)).mpr hw',sq_pos_of_pos hL]
  have hc := rear_cylindrical hρ he.1 (show MarkedBendBridge.cylinder (L/100) η ≤ w-L/100 by
    linarith [(cut_lt_cylinder hρ he.1).2])
  exact ⟨w,v,hm,hv.trans hc,heq⟩

theorem shell_norm (hL : 0 < L) (hx : Shell L x) : normSq x < (20*L)^2 := by
  have hu := hx.2
  simp only [normSq,pole,Prod.fst_sub,Prod.snd_sub] at hu
  unfold normSq
  linarith [sq_nonneg (x.1-2*L),sq_nonneg (x.2.1-2*L),sq_nonneg (x.2.2-2*L),
    sq_pos_of_pos hL]

theorem bubble_shell (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hx : Shell L (bubble a L η q)) : forward L (bubble a L η q) := by
  have hq : ‖q‖ ≤ L := by
    by_contra! h
    have hu := shell_norm hL hx
    rw [bubble_outer ha hL he h.le,flat_sq ha] at hu
    linarith [sq_nonneg ‖q‖]
  let F := MarkedFrame.frame a L 1
  let n := MarkedRound.offset F L L η q
  let t := MarkedRound.position L L η q
  have hs : Section L L η t ‖n‖ := MarkedRound.actual_section hL he ⟨hL.le,le_rfl⟩ F
    ⟨q,mem_closedBall_zero_iff.mpr hq⟩
  have hn : ⟪n,deriv (improved a L 1) t⟫ = 0 := MarkedFrame.frame_normal ha L 1 _ _
  have heq : bubble a L η q = FourDisk.coords (improved a L 1 t + n) := rfl
  have hm : normSq (bubble a L η q - pole L) =
      ‖improved a L 1 t + n - originAt L‖^2 :=
    FourDisk.sq_formula (improved a L 1 t + n - originAt L)
  rw [Shell,hm] at hx
  have hu : t < 4*L := by
    have hb := norm_le_norm_sub_add (improved a L 1 t + n) (originAt L)
    rw [origin_norm hL.le] at hb
    have hd := norm_sub_le (improved a L 1 t + n) n
    rw [add_sub_cancel_right,EntireStem.raynorm ha] at hd
    have hr := (Section.limits he ⟨hL.le,le_rfl⟩ hs).2.2.1
    have hdist := le_of_sq_le_sq hx.2 (by positivity : 0 ≤ 2*L/3)
    linarith [station_bound hL le_rfl,le_abs_self t]
  have hv (i : Fin 3) : L < (improved a L 1 t + n) i := by
    cases hs with
    | cap s ht _ hR =>
      rw [ht] at hn hu hx
      have hh := (inner_geometry ha hL (Or.inr rfl) hu hn).1.trans hR
      linarith [hx.1,sq_pos_of_pos hL]
    | shaft s ht hcut _ hR =>
      rw [ht] at hu ⊢
      obtain ⟨_,hδ,hη⟩ := scale_conditions he
      exact lt_trans (show L < L + L/10000/2 by linarith)
        (moving_clearance a hL hu.le hδ he.1.le hη hcut hR.le i)
    | elbow u hu' ht _ => linarith [(elbow_bounds L he.1.le hu').2.2.1,he.2]
    | plane ht _ _ => linarith
  rw [heq]
  exact ⟨hv 0,hv 1,hv 2⟩

theorem transverse_bound {v : Plane} (hv : ‖v‖ = η) (j : Fin 2) :
    -η ≤ v j ∧ v j ≤ η := by
  rw [← abs_le,← Real.norm_eq_abs,← hv]
  exact PiLp.norm_apply_le v j

def proj (x : Pt) := x.1 + x.2.1

theorem pair_low (hL : 0 < L) (he : widthOK L η) (h : shaft L η i x)
    (hi : i = 0 ∨ i = 1) : proj x < 2*L - L/8 := by
  obtain ⟨w,v,hw,hv,rfl⟩ := h
  rw [proj,frame_place]
  rcases hi with rfl|rfl <;> simp [place] <;>
    linarith [(transverse_bound hv 0).2,he.2]

theorem other_high (hL : 0 < L) (he : widthOK L η) (h : shaft L η 2 x) :
    2*L-L/8 < proj x ∧ x.2.2 < L := by
  obtain ⟨w,v,hw,hv,rfl⟩ := h
  rw [proj,frame_place]
  simp [place]
  constructor <;> linarith [(transverse_bound hv 0).1,(transverse_bound hv 1).1,he.2]

theorem ordinary_distinct (hL : 0 < L) (he : widthOK L η)
    (h : shaft L η 0 x) (h' : shaft L η 1 x) : False := by
  obtain ⟨w,v,hw,_,rfl⟩ := h
  obtain ⟨t,u,_,hu,hx⟩ := h'
  rw [frame_place,frame_place] at hx
  have heq := congrArg Prod.fst hx
  simp [place] at heq
  linarith [(transverse_bound hu 0).1,he.2]

def rotating (L η θ : ℝ) (i : Fin 3) (p : Plane) := twist L θ (tips L η i p)

theorem rotating_low (hL : 0 < L) (he : widthOK L η) (hi : i = 0 ∨ i = 1)
    (hx : Shell L (rotating L η θ i p)) : proj (rotating L η θ i p) < 2*L-L/8 := by
  rw [Shell,rotating,twist_radius] at hx
  rw [proj,rotating,twist_fixed]
  exact pair_low hL he (ordinary_shell hL he hx) hi

theorem separated (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (θ : ℝ)
    (hx : Shell L x) :
    (x ∈ range (rotating L η θ 0) → x ∉ range (rotating L η θ 1)) ∧
    (∀ i : Fin 3, i = 0 ∨ i = 1 → x ∈ range (rotating L η θ i) →
      x ∉ range (tips L η 2) ∧ x ∉ range (bubble a L η)) ∧
    (x ∈ range (tips L η 2) → x ∉ range (bubble a L η)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,rfl⟩ ⟨q,hq⟩
    have hz := twist_inj L θ (show twist L θ (tips L η 1 q) = twist L θ (tips L η 0 p) from hq)
    rw [Shell,rotating,twist_radius] at hx
    refine ordinary_distinct hL he (ordinary_shell hL he hx) ?_
    rw [← hz]
    exact ordinary_shell hL he (by rwa [hz])
  · rintro i hi ⟨p,rfl⟩
    have hl := rotating_low hL he hi hx
    constructor
    · rintro ⟨q,hq⟩
      rw [← hq] at hx hl
      exact hl.not_ge (other_high hL he (ordinary_shell hL he hx)).1.le
    rintro ⟨q,hq⟩
    rw [← hq] at hx hl
    obtain ⟨h₁,h₂,_⟩ := bubble_shell ha hL he hx
    unfold proj at hl
    linarith
  rintro ⟨p,rfl⟩ ⟨q,hq⟩
  have hl := (other_high hL he (ordinary_shell hL he hx)).2
  rw [← hq] at hx hl
  exact hl.not_ge (bubble_shell ha hL he hx).2.2.le

end SphereQ.Relative.Model
end
