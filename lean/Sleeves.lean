import Glued

/-!
# Four labeled sleeves on the complete chart

The sphere on which we test incidence has squared radius d² + η² about P.
Varying d in [L/4,L/2] gives a *closed annulus* around the intended cut.
All four circles are realized on the parametrized disks. Both the exclusion
of other sheets and the transversality test use the entire source planes.
-/

noncomputable section
open Set Filter Metric MarkedBend MarkedDisks MarkedProfile MarkedRound
open MarkedBendBridge MarkedBendBridge.Shorten
open scoped Topology RealInnerProductSpace
namespace ChartMovie.Sleeves

variable {a : Fin 3 → ℝ} {L η t d q : ℝ} {p : Plane} {X : FixedFoot.Point}

abbrev Band (L d : ℝ) : Prop := d ∈ Icc (L/4) (L/2)

/-- Distance from P along the axis at which the surface meets the sphere. -/
def cutDistance (L η : ℝ) := Real.sqrt ((L/3)^2 - η^2)

theorem cut_spec (hL : 0 < L) (he : widthOK L η) :
    L/4 < cutDistance L η ∧ cutDistance L η < L/3 ∧
    cutDistance L η ^ 2 + η^2 = (L/3)^2 ∧
    (cutDistance L η - L/3)^2 + η^2 < (L/5)^2 ∧
    ∀ u, 0 ≤ u → (u^2 + η^2 = (L/3)^2 ↔ u = cutDistance L η) := by
  obtain ⟨u,hu,_,hnear,hunique⟩ :=
    MarkedTips.Exterior.surface_port hL he.1.le (by linarith [he.2])
  have hu0 : 0 < u := by linarith
  have h := (hunique u hu0.le).mpr rfl
  have hcut : cutDistance L η = u := by
    rw [cutDistance, show (L/3)^2 - η^2 = u^2 by linarith, Real.sqrt_sq hu0.le]
  rw [hcut]
  refine ⟨hu, ?_, h, hnear, hunique⟩
  apply (sq_lt_sq₀ hu0.le (by positivity)).mp
  linarith only [h, sq_pos_of_pos he.1]

theorem cut_band (hL : 0 < L) (he : widthOK L η) : Band L (cutDistance L η) :=
  ⟨(cut_spec hL he).1.le, by linarith [(cut_spec hL he).2.1]⟩

private theorem band_small (hL : 0 < L) (he : widthOK L η) (hd : Band L d) :
    d^2 + η^2 < (3*L/4)^2 := by
  have hd0 : 0 < d := by linarith [hd.1]
  nlinarith only [(sq_le_sq₀ hd0.le (by positivity)).mpr hd.2,
    (sq_le_sq₀ he.1.le (by positivity)).mpr he.2, sq_pos_of_pos hL]

private theorem station_small (hL : 0 < L) (hd : Band L d) : station L d < 3*L := by
  unfold station
  linarith only [hL, hd.2, station_bound hL le_rfl]

/-- The unshortened source station. The same shortening is used by the movie. -/
theorem inverse_station (hL : 0 < L) (hd : Band L d) {q : ℝ}
    (hq : move L L q = station L d) : q ∈ Ioo (L/8) (3*L) := by
  have hmono := move_strict hL (s := L) ⟨hL.le,le_rfl⟩
  constructor
  · apply hmono.lt_iff_lt.mp
    rw [hq,move_first hL le_rfl,station,station]
    linarith only [hd.1,hL]
  · apply hmono.lt_iff_lt.mp
    rw [hq,move_last hL (by linarith : 23*L/8 ≤ 3*L)]
    exact station_small hL hd

theorem station_exists (hL : 0 < L) (hd : Band L d) :
    ∃! q, q ∈ Ioo (L/8) (3*L) ∧ move L L q = station L d := by
  obtain ⟨q,hq⟩ := move_surjective hL L (station L d)
  exact ⟨q, ⟨inverse_station hL hd hq, hq⟩, fun _ h =>
    (move_strict hL ⟨hL.le,le_rfl⟩).injective (h.2.trans hq.symm)⟩

section Meridian
variable {ρ j D T r w : ℝ}

/-- The round formula stays flat for all radial parameters beyond the rim. -/
private theorem before_elbow (h : Sizes ρ η j D T) (hr : 0 ≤ r)
    (hw : (model ρ η j D).w r < D - η) : r < j := by
  by_contra! hj
  rcases le_total r T with hT|hT
  · exact hw.not_ge (h.cylindrical.2.trans
      (h.round.monotone ⟨h.jpos.le,hj.trans hT⟩ ⟨hr,hT⟩ hj))
  · have he : (model ρ η j D).w r = D := (h.flat (h.rim.le.trans hT)).2
    linarith only [hw,he,h.width]

/-- Input depth is an ordinary real number here. The output comprises the
actual source radius and the whole transverse fiber, even after rescaling. -/
private theorem realize_depth (h : Sizes ρ η j D T) (hw : w ∈ Ioo (2*ρ) (D-η))
    {v : Plane} (hv : ‖v‖ = η) :
    ∃ p : Plane, ‖p‖ < j ∧ revolve (model ρ η j D) p = (v,w) := by
  obtain ⟨r,hr,hw'⟩ := h.reaches (w := w) ⟨by linarith [h.pos,hw.1],hw.2.le⟩
  have hr' : r < j := before_elbow h hr.1 (hw'.trans_lt hw.2)
  have hR : (model ρ η j D).R r = η := by
    rw [h.rear hr,hw']
    exact rear_cylindrical h.pos h.width
      (by linarith [(cut_lt_cylinder h.pos h.width).2, hw.1])
  obtain ⟨p,hp,hv'⟩ := revolve_surjective_fiber h.round.profile
    ⟨hr.1,hr.2.trans h.round.join.2.le⟩ v (by rw [hv,hR])
  exact ⟨p, hp.trans_lt hr', by rw [hv',hw']⟩

/-- A point at the specified spherical distance cannot lie on a cap or
flare. The parameter c is the axial shift between w and the rear profile. -/
private theorem identify_depth (hL : 0 < L) (he : widthOK L η) (hd : Band L d)
    (hρ : ρ ∈ Ioc 0 (L/100)) (hη : η ≤ ρ) {c : ℝ} (hc : c ≤ ρ) (hw : -ρ ≤ w)
    (hs : w^2 + rearRadius ρ η (w-c)^2 = d^2 + η^2) :
    w = d ∧ rearRadius ρ η (w-c) = η := by
  have hR := rear_bound hρ.1 ⟨he.1.le,hη⟩ (w-c)
  have hbig : L/8 < w := by
    by_contra! h
    have hw' := sq_le_sq' (show -(L/8) ≤ w by linarith [hρ.2]) h
    nlinarith only [hs,hR,hw', (sq_le_sq₀ hρ.1.le (by positivity)).mpr hρ.2,
      (sq_le_sq₀ (by positivity) (by linarith [hd.1])).mpr hd.1,
      sq_nonneg η,sq_pos_of_pos hL]
  have heq := rear_cylindrical hρ.1 he.1
    (show cylinder ρ η ≤ w-c by linarith [hρ.2, (cut_lt_cylinder hρ.1 he.1).2])
  rw [heq] at hs
  exact ⟨(sq_eq_sq₀ (by linarith) (by linarith [hd.1])).mp (add_right_cancel hs),heq⟩

end Meridian

abbrev tipModel (L η : ℝ) := model (L/100) η (L/10) L

/-- The first coordinate of 'frame i' is transverse, the second is the
distance along the *negative* i-th coordinate ray. -/
def ordinary (i : Fin 3) (L η d : ℝ) (X : FixedFoot.Point) : Prop :=
  ∃ v : Plane, ‖v‖ = η ∧ X = pole L + frame i (v,d)

/-- The fourth ray goes along u = (1,1,1)/√3. -/
def diagonal (a : Fin 3 → ℝ) (L η d : ℝ) (X : FixedFoot.Point) : Prop :=
  ∃ n : E, ⟪n,dir a 1⟫ = 0 ∧ ‖n‖ = η ∧
    X = FourDisk.coords (originAt L + (d • dir a 1 + n))

def circle (a : Fin 3 → ℝ) (L η d : ℝ) (i : Fin 4) (X : FixedFoot.Point) : Prop :=
  Fin.lastCases (diagonal a L η d X) (fun j => ordinary j L η d X) i

@[simp] theorem circle_retained (i : Fin 3) :
    circle a L η d i.castSucc X ↔ ordinary i L η d X := by
  simp [circle]

@[simp] theorem circle_added :
    circle a L η d (Fin.last 3) X ↔ diagonal a L η d X := by
  simp only [circle,Fin.lastCases_last]

private theorem retained_eq (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (i : Fin 3) (p : Plane) :
    complete hL he a t (.inl (i,p)) = disk i L (tipModel L η) p :=
  retained_after hL he a ht i p

private theorem added_eq (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (p : Plane) :
    complete hL he a t (.inr p) =
      FourDisk.coords (fourthMap a (MarkedFrame.frame a L 1) L L η p) :=
  congrArg FourDisk.coords (congrFun (fourth_after ha L η (by linarith : 1 ≤ t)) p)

private theorem frame_sq (i : Fin 3) (v : Plane) (d : ℝ) :
    normSq (frame i (v,d)) = d^2 + ‖v‖^2 := by
  change normSq (place i (-d) (v 0) (v 1)) = _
  rw [normSq_place, plane_norm,neg_sq,add_assoc]

private theorem shift_sq (L : ℝ) (Y : E) :
    normSq (FourDisk.coords Y - pole L) = ‖Y - originAt L‖^2 :=
  FourDisk.sq_formula (Y - originAt L)

private theorem ordinary_sq {i : Fin 3} (h : ordinary i L η d X) :
    normSq (X - pole L) = d^2 + η^2 := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [add_sub_cancel_left,frame_sq,hv]

private theorem diagonal_sq (ha : signOK a) (h : diagonal a L η d X) :
    normSq (X - pole L) = d^2 + η^2 := by
  obtain ⟨n,hn,hR,rfl⟩ := h
  rw [shift_sq,add_sub_cancel_left,norm_add_sq_real,norm_smul,dir_unit ha,
    mul_one,Real.norm_eq_abs,sq_abs,real_inner_comm,inner_smul_right,hn,hR]
  ring

theorem circle_sq (ha : signOK a) {i : Fin 4} (h : circle a L η d i X) :
    normSq (X - pole L) = d^2 + η^2 := by
  induction i using Fin.lastCases with
  | last => exact diagonal_sq ha (circle_added.mp h)
  | cast j => exact ordinary_sq (circle_retained j |>.mp h)

private theorem retained_sq (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (i : Fin 3) (p : Plane) :
    normSq (complete hL he a t (.inl (i,p)) - pole L) =
      (tipModel L η).w ‖p - center L‖ ^ 2 +
      ‖(revolve (tipModel L η) (p - center L)).1‖^2 := by
  rw [retained_eq hL he a ht,disk,add_sub_cancel_left]
  exact frame_sq i _ _

/-- The forward implication on a whole retained plane detects the actual
radial parameter and the depth used by the movie. -/
theorem retained_forward (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (hd : Band L d) (i : Fin 3)
    (hs : normSq (complete hL he a t (.inl (i,p)) - pole L) = d^2 + η^2) :
    ‖p - center L‖ < L/10 ∧ (tipModel L η).w ‖p - center L‖ = d ∧
    ordinary i L η d (complete hL he a t (.inl (i,p))) := by
  let u := p - center L
  let m := tipModel L η
  have hm := retained_sizes hL (η := η) (fine he i)
  rw [retained_sq hL he a ht] at hs
  change m.w ‖u‖ ^ 2 + ‖(revolve m u).1‖^2 = d^2 + η^2 at hs
  have hw : m.w ‖u‖ < L - η := by
    have hlt : m.w ‖u‖ ^ 2 < (3*L/4)^2 := by
      linarith only [hs, band_small hL he hd, sq_nonneg ‖(revolve m u).1‖]
    linarith only [le_of_sq_le_sq hlt.le (by positivity), he.2, hL]
  have hr := before_elbow hm (norm_nonneg u) hw
  have hr' := hr.le.trans hm.round.join.2.le
  have hnonneg : 0 ≤ m.w ‖u‖ := hm.round.profile.depth_nonneg ⟨norm_nonneg u,hr'⟩
  have hrad : ‖(revolve m u).1‖ = rearRadius (L/100) η (m.w ‖u‖ - L/100) :=
    (hm.round.profile.image_radius hr').trans (hm.rear ⟨norm_nonneg _,hr.le⟩)
  rw [hrad] at hs
  obtain ⟨hw',hη⟩ := identify_depth hL he hd (ρ := L/100) ⟨by positivity,le_rfl⟩
    (by linarith [he.2]) le_rfl (by linarith) hs
  refine ⟨hr,hw', (revolve m u).1,hrad.trans hη,?_⟩
  rw [retained_eq hL he a ht,disk,← hw']
  rfl

/-- All azimuths of each of the three normal circles occur on its own disk. -/
theorem retained_reverse (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (hd : Band L d) {i : Fin 3} (hp : ordinary i L η d X) :
    ∃ p : Plane, ‖p - center L‖ < L/10 ∧ complete hL he a t (.inl (i,p)) = X := by
  obtain ⟨v,hv,rfl⟩ := hp
  obtain ⟨p,hp,hrev⟩ := realize_depth (retained_sizes hL (η := η) (fine he i))
    (w := d) ⟨by linarith [hd.1],by linarith [hd.2,he.2]⟩ hv
  refine ⟨p + center L,by rw [add_sub_cancel_right]; exact hp,?_⟩
  rw [retained_eq hL he a ht,disk,add_sub_cancel_right,tipModel,hrev]

/-- The direction of the frame may depend on the initial signs, but every
vector in the perpendicular plane is attained at the chosen station. -/
theorem added_reverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) (hp : diagonal a L η d X) :
    ∃ p : Plane, ‖p‖ < L/2 ∧ position L L η p = station L d ∧
      complete hL he a t (.inr p) = X := by
  obtain ⟨n,hn,hR,rfl⟩ := hp
  obtain ⟨q,⟨hq,hmove⟩,_⟩ := station_exists hL hd
  have hst : station L d < 4*L := by linarith [station_small hL hd]
  let F := MarkedFrame.frame a L 1
  have hf (v : Plane) : ⟪F (station L d) v,dir a 1⟫ = 0 := by
    rw [← inner_tangent a hL hst]
    exact MarkedFrame.frame_normal ha _ _ _ _
  obtain ⟨v,hv⟩ := onto_normal (dir_unit ha 1) (F (station L d)) hf hn
  have hv' : ‖v‖ = η := by rw [← LinearIsometry.norm_map (F (station L d)),hv,hR]
  obtain ⟨p,hr,hrv⟩ := realize_depth (fourth_sizes hL he)
    (w := q + L/10000) ⟨by linarith [hq.1],by linarith [hq.2,he.2]⟩ hv'
  have hw : (fourth L η).w ‖p‖ = q + L/10000 := congrArg Prod.snd hrv
  have hvp : (revolve (fourth L η) p).1 = v := congrArg Prod.fst hrv
  have hpos : position L L η p = station L d := by
    rw [position,hw,add_sub_cancel_right,hmove]
  refine ⟨p,hr,hpos,?_⟩
  rw [added_eq ha hL he ht,fourthMap,offset,hpos,hvp,inner_center a hL (Or.inr rfl) hst.le]
  rw [add_assoc,show MarkedFrame.frame a L 1 (station L d) v = n from hv]

private theorem added_inside (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d)
    (hs : normSq (complete hL he a t (.inr p) - pole L) = d^2 + η^2) :
    ‖p‖ < L := by
  change normSq (FourDisk.coords (fourthStage a L η t p) - pole L) = _ at hs
  rw [shift_sq] at hs
  have hb : ‖fourthStage a L η t p - originAt L‖ < 3*L/4 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (hs.trans_lt (band_small hL he hd))
  have hu := norm_le_norm_sub_add (fourthStage a L η t p) (originAt L)
  rw [origin_norm hL.le] at hu
  have hu' : ‖fourthStage a L η t p‖ < 20*L := by
    linarith only [hL,hu,hb,station_bound hL le_rfl]
  by_contra! hp
  have h := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hu'
  rw [outer_formula ha hL he t hp,standard,flat_norm ha,
    rim_end (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 2))] at h
  linarith only [h,sq_nonneg ‖p‖]

private theorem diagonal_section (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hd : Band L d) {n : E} (hm : Section L L η q ‖n‖)
    (hn : ⟪n,deriv (improved a L 1) q⟫ = 0)
    (hs : ‖improved a L 1 q + n - originAt L‖^2 = d^2 + η^2) :
    q = station L d ∧ ‖n‖ = η := by
  have hb : ‖improved a L 1 q + n - originAt L‖ < 3*L/4 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (hs.trans_lt (band_small hL he hd))
  have hu := norm_le_norm_sub_add (improved a L 1 q + n) (originAt L)
  rw [origin_norm hL.le] at hu
  have hsub := norm_sub_le (improved a L 1 q + n) n
  rw [add_sub_cancel_right,EntireStem.raynorm ha] at hsub
  have hq : q < 4*L := by
    linarith only [hu,hb,hL,hsub,le_abs_self q,station_bound hL le_rfl,
      (Section.limits he ⟨hL.le,le_rfl⟩ hm).2.2.1]
  cases hm with
  | cap z ht _ hr =>
    subst q
    rw [(inner_geometry ha hL (Or.inr rfl) hq hn).1,hr] at hs
    nlinarith only [hs, sq_pos_of_pos hL, sq_nonneg η,
      (sq_le_sq₀ (by positivity) (by linarith [hd.1])).mpr hd.1]
  | shaft z ht hz _ hr =>
    subst q
    rw [(inner_geometry ha hL (Or.inr rfl) hq hn).1,hr] at hs
    have hδ : 0 < L/10000 := by positivity
    have hz' := (cut_lower hδ he.1.le (by linarith [he.2])).trans hz
    have hi := identify_depth hL he hd (ρ := L/10000) ⟨hδ,by linarith⟩
      (by linarith [he.2]) (c := 0) hδ.le (w := z) (by linarith) (by rwa [sub_zero])
    rw [sub_zero] at hi
    exact ⟨congrArg (station L) hi.1,hr.trans hi.2⟩
  | elbow u hu ht _ => linarith [(elbow_bounds L he.1.le hu).2.2.1,he.2]
  | plane ht _ _ => linarith

theorem added_forward (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d)
    (hs : normSq (complete hL he a t (.inr p) - pole L) = d^2 + η^2) :
    ‖p‖ < L/2 ∧ position L L η p = station L d ∧
    diagonal a L η d (complete hL he a t (.inr p)) := by
  have hp := added_inside ha hL he ht hd hs
  rw [added_eq ha hL he ht,shift_sq] at hs
  let F := MarkedFrame.frame a L 1
  let n := offset F L L η p
  have hm : Section L L η (position L L η p) ‖n‖ :=
    actual_section hL he ⟨hL.le,le_rfl⟩ F ⟨p,mem_closedBall_zero_iff.mpr hp.le⟩
  have hn : ⟪n,deriv (improved a L 1) (position L L η p)⟫ = 0 :=
    MarkedFrame.frame_normal ha L 1 _ _
  obtain ⟨hpos,hR⟩ := diagonal_section ha hL he hd hm hn hs
  have hq := inverse_station hL hd (q := (fourth L η).w ‖p‖ - L/10000) hpos
  have hst : station L d < 4*L := by linarith [station_small hL hd]
  rw [hpos,inner_tangent a hL hst] at hn
  refine ⟨before_elbow (fourth_sizes hL he) (norm_nonneg p) ?_, hpos, n, hn, hR, ?_⟩
  · change (fourth L η).w ‖p‖ < _
    linarith only [hL,he.2,hq.2]
  · rw [added_eq ha hL he ht,fourthMap,hpos,inner_center a hL (Or.inr rfl) hst.le,add_assoc]

/-! ## Labeled preimages and separation -/

/-- Interior of the four original working disks in the complete source. -/
def interiorSource (L : ℝ) : Source Plane → Prop
  | .inl (_,p) => ‖p‖ < 2*L
  | .inr p => ‖p‖ < L

theorem forward (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) {x : Source Plane}
    (hs : normSq (complete hL he a t x - pole L) = d^2 + η^2) :
    circle a L η d (label x) (complete hL he a t x) ∧ interiorSource L x := by
  rcases x with ⟨i,p⟩|p
  · obtain ⟨hr,_,hc⟩ := retained_forward hL he a ht hd i hs
    refine ⟨(circle_retained i).mpr hc,?_⟩
    have hcenter : ‖center L‖ ≤ 3*L/2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [plane_norm,center_apply,center_apply]
      linarith only [sq_nonneg L]
    change ‖p‖ < 2*L
    linarith only [hr,hcenter,hL,norm_le_norm_sub_add p (center L)]
  · obtain ⟨hr,_,hc⟩ := added_forward ha hL he ht hd hs
    exact ⟨circle_added.mpr hc, show ‖p‖ < L by linarith⟩

/-- Exact two-sided incidence for every concentric sphere in the sleeve.
The quantifier in 'hits' runs over all four complete labeled planes. -/
theorem complete_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) (i : Fin 4) (X : FixedFoot.Point) :
    (normSq (X - pole L) = d^2 + η^2 ∧ hits label (complete hL he a t) X i) ↔
      circle a L η d i X := by
  constructor
  · rintro ⟨hs,x,rfl,rfl⟩
    exact (forward ha hL he ht hd hs).1
  intro hc
  refine ⟨circle_sq ha hc,?_⟩
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨p,_,_,hp⟩ := added_reverse ha hL he ht hd (circle_added.mp hc)
    exact ⟨.inr p,rfl,hp⟩
  | cast i =>
    obtain ⟨p,_,hp⟩ := retained_reverse hL he a ht hd ((circle_retained i).mp hc)
    exact ⟨.inl (i,p),rfl,hp⟩

/-- Each circle is nonempty even when the initial normal points down the
opposite diagonal. -/
theorem circle_nonempty (a : Fin 3 → ℝ) (L d : ℝ) (hη : 0 ≤ η) (i : Fin 4) :
    ∃ X, circle a L η d i X := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨n,hn,hR⟩ := MarkedBendBridge.circle_nonempty a hη
    exact ⟨_,circle_added.mpr ⟨n,hn,hR,rfl⟩⟩
  | cast i =>
    let v : Plane := WithLp.toLp 2 ![η,0]
    have hv : ‖v‖ = η := by
      apply (sq_eq_sq₀ (norm_nonneg _) hη).mp
      rw [plane_norm, show v 0 = η from rfl,show v 1 = 0 from rfl]
      ring
    exact ⟨_,(circle_retained i).mpr ⟨v,hv,rfl⟩⟩

private def coordinate (X : FixedFoot.Point) : Fin 3 → ℝ := ![X.1,X.2.1,X.2.2]

private theorem low_coordinate (hL : 0 < L) (he : widthOK L η) (hd : Band L d)
    {i : Fin 4} (h : circle a L η d i X) (j : Fin 3) :
    coordinate X j < L-L/8 ↔ i = j.castSucc := by
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨n,_,hn,rfl⟩ := circle_added.mp h
    have hδ : 0 < L/10000 := by positivity
    have hc := cut_lt_cylinder hδ he.1
    have hx := exit_positive hL he a (q := d) (n := n)
      (by linarith [hc.1,hc.2,hd.1]) (by rw [hn]; linarith [sq_nonneg η]) j
    have hcoord :
        coordinate (FourDisk.coords (originAt L + (d • dir a 1 + n))) j =
          L + (d • dir a 1 + n) j := by fin_cases j <;> rfl
    rw [hcoord]
    exact iff_of_false (by linarith) (Ne.symm (Fin.castSucc_ne_last j))
  | cast i =>
    obtain ⟨v,hv,rfl⟩ := (circle_retained i).mp h
    have bound (k : Fin 2) : L-L/8 < L + v k := by
      have hu := PiLp.norm_apply_le v k
      rw [Real.norm_eq_abs,hv] at hu
      linarith only [hL,he.2,(abs_le.mp hu).1]
    have hlt : L-d < L-L/8 := by linarith only [hd.1,hL]
    rw [frame_place]
    fin_cases i <;> fin_cases j <;>
      simp [coordinate,place,hlt,(bound 0).not_gt,(bound 1).not_gt]

/-- Reading the low coordinates recovers the label, even for two points
initially presented with different distances along their respective axes. -/
theorem separated (hL : 0 < L) (he : widthOK L η) (hd : Band L d) {d' : ℝ}
    (hd' : Band L d') {i j : Fin 4} (h : circle a L η d i X)
    (h' : circle a L η d' j X) : i = j := by
  have eq (k : Fin 3) : i = k.castSucc ↔ j = k.castSucc :=
    (low_coordinate hL he hd h k).symm.trans (low_coordinate hL he hd' h' k)
  clear h h'
  induction i using Fin.lastCases with
  | cast i => exact ((eq i).mp rfl).symm
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => exact (eq j).mpr rfl

/-- No second preimage of any label occurs in the entire source. -/
theorem unique_preimage (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) {i : Fin 4} (hc : circle a L η d i X) :
    ∃ x : Source Plane, label x = i ∧ interiorSource L x ∧
      complete hL he a t x = X ∧ ∀ y, complete hL he a t y = X → y = x := by
  obtain ⟨hs,x,hx,rfl⟩ := (complete_iff ha hL he ht hd i X).mpr hc
  obtain ⟨hcx,hint⟩ := forward ha hL he ht hd hs
  refine ⟨x,hx,hint,rfl,?_⟩
  intro y hy
  have hcy := (forward ha hL he ht hd (x := y) (by rw [hy]; exact hs)).1
  rw [hy] at hcy
  exact (family hL (fine he)).same_sheet (clock_active hL t)
    (FourDisk.coords_injective.comp (entire_injective ha hL he t)) y x
    (separated hL he hd hd hcy hcx) hy

theorem port_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (i : Fin 4) (X : FixedFoot.Point) :
    (normSq (X - pole L) = (L/3)^2 ∧ hits label (complete hL he a t) X i) ↔
      circle a L η (cutDistance L η) i X := by
  rw [← (cut_spec hL he).2.2.1]
  exact complete_iff ha hL he ht (cut_band hL he) i X

/-! ## Transversality on the source planes -/

/-- Increase the radius about the relevant disk center in its own source
plane. Thus the derivative test uses a smooth source curve through the
specified preimage, including when axial shortening is active. -/
def spoke (L : ℝ) (x : Source Plane) (k : ℝ) : Source Plane :=
  match x with
  | .inl (i,p) => .inl (i, k • (p - center L) + center L)
  | .inr p => .inr (k • p)

@[simp] theorem spoke_one (L : ℝ) (x : Source Plane) : spoke L x 1 = x := by
  rcases x with ⟨i,p⟩|p <;> simp [spoke]

private theorem scaled_norm {k : ℝ} (hk : 0 < k) (v : Plane) : ‖k • v‖ = k * ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]

private theorem shaft_speed {ρ j D T r : ℝ} (h : Sizes ρ η j D T)
    (hr : r ∈ Ico 0 j) (hw : 2*ρ < (model ρ η j D).w r) :
    let m := model ρ η j D
    0 < deriv (fun k : ℝ => m.w (k*r)) 1 ∧
      ∀ᶠ k : ℝ in 𝓝 1, k*r < T ∧ m.R (k*r) = η := by
  let m := model ρ η j D
  have h0 : 0 < r := by
    rcases hr.1.eq_or_lt with he|he
    · subst r
      rw [h.round.profile.pole] at hw
      linarith only [hw,h.pos]
    exact he
  have hd : DifferentiableAt ℝ m.w r := (h.depth_smooth hr.1).differentiableAt (by simp)
  have hR : m.R =ᶠ[𝓝 r] fun _ => η := by
    filter_upwards [lt_mem_nhds h0,gt_mem_nhds hr.2,
      hd.continuousAt.eventually (lt_mem_nhds hw)] with u hu hu' hw'
    exact (h.rear ⟨hu.le,hu'.le⟩).trans (rear_cylindrical h.pos h.width
      (by linarith only [hw',h.pos,(cut_lt_cylinder h.pos h.width).2]))
  have hv : 0 < deriv m.w r := by
    have hf : Forward (deriv m.w r) (deriv m.R r) := h.speed hr.1
    rw [hR.deriv_eq,deriv_const'] at hf
    exact hf.1.lt_of_ne (fun he => (lt_irrefl (0 : ℝ)) (hf.2 he.symm))
  have hk : HasDerivAt (fun k : ℝ => k*r) r 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).mul_const r
  have hd' : HasDerivAt m.w (deriv m.w r) (1*r) := by rw [one_mul]; exact hd.hasDerivAt
  have hk' : Tendsto (fun k : ℝ => k*r) (𝓝 1) (𝓝 r) := by
    simpa only [one_mul] using hk.continuousAt.tendsto
  refine ⟨?_, hk'.eventually ((gt_mem_nhds (hr.2.trans h.round.join.2) : ∀ᶠ u in 𝓝 r, u < T).and hR)⟩
  change 0 < deriv (m.w ∘ fun k : ℝ => k*r) 1
  rw [(hd'.comp 1 hk).deriv]
  exact mul_pos hv h0

private theorem square_speed {f : ℝ → ℝ} (h : 0 < f 1) (hd : 0 < deriv f 1) (η : ℝ) :
    0 < deriv (fun k : ℝ => (f k)^2 + η^2) 1 := by
  have hf := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
  have he : HasDerivAt (fun k : ℝ => (f k)^2 + η^2) (2 * f 1 * deriv f 1) 1 := by
    simpa using! (hf.pow 2).add_const (η^2)
  rw [he.deriv]
  positivity

private theorem ordinary_speed (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (hd : Band L d) (i : Fin 3)
    (hs : normSq (complete hL he a t (.inl (i,p)) - pole L) = d^2 + η^2) :
    0 < deriv (fun k => normSq (complete hL he a t (spoke L (.inl (i,p)) k) - pole L)) 1 := by
  obtain ⟨hr, hw, _⟩ := retained_forward hL he a ht hd i hs
  let r := ‖p - center L‖
  let m := tipModel L η
  let f := fun k : ℝ => m.w (k*r)
  have hm := retained_sizes hL (η := η) (fine he i)
  have hw' : 2*(L/100) < m.w r := by rw [show m.w r = d from hw]; linarith [hd.1]
  obtain ⟨hf,hr'⟩ := shaft_speed hm ⟨norm_nonneg _,hr⟩ hw'
  have hfe : 0 < f 1 := by
    unfold f
    rw [one_mul]
    linarith
  have heq : (fun k => normSq (complete hL he a t (spoke L (.inl (i,p)) k) - pole L))
      =ᶠ[𝓝 1] (fun k => (f k)^2 + η^2) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1),hr'] with k hk hkr
    rw [spoke,retained_sq hL he a ht,add_sub_cancel_right]
    have hB : ‖k • (p - center L)‖ ≤ 2*(L/10) := by rw [scaled_norm hk]; exact hkr.1.le
    rw [hm.round.profile.image_radius hB,scaled_norm hk,hkr.2]
  rw [heq.deriv_eq]
  exact square_speed hfe hf η

private theorem added_sq (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hp : ‖p‖ ≤ L) (hpos : position L L η p = station L q)
    (hq : station L q < 4*L) :
    normSq (complete hL he a t (.inr p) - pole L) = q^2 + (fourth L η).R ‖p‖ ^ 2 := by
  let F := MarkedFrame.frame a L 1
  let n := offset F L L η p
  have hn : ⟪n,deriv (improved a L 1) (station L q)⟫ = 0 := by
    rw [← hpos]
    exact MarkedFrame.frame_normal ha L 1 _ _
  have hr : ‖n‖ = (fourth L η).R ‖p‖ := by
    unfold n
    rw [offset,LinearIsometry.norm_map,
      (fourth_verified hL he).1.profile.image_radius hp]
  rw [added_eq ha hL he ht,shift_sq,fourthMap,hpos]
  exact (inner_geometry ha hL (Or.inr rfl) hq hn).1.trans (by rw [hr])

private theorem diagonal_speed (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d)
    (hs : normSq (complete hL he a t (.inr p) - pole L) = d^2 + η^2) :
    0 < deriv (fun k => normSq (complete hL he a t (spoke L (.inr p) k) - pole L)) 1 := by
  obtain ⟨hr, hpos, _⟩ := added_forward ha hL he ht hd hs
  let m := fourth L η
  let f := fun k : ℝ => m.w (k*‖p‖)
  let g := fun k : ℝ => move L L (f k - L/10000) - Real.sqrt 3 * L
  have hq := inverse_station hL hd (q := m.w ‖p‖ - L/10000) hpos
  have hw : 2*(L/10000) < m.w ‖p‖ := by linarith [hq.1]
  obtain ⟨hf,hr'⟩ := shaft_speed (fourth_sizes hL he) ⟨norm_nonneg _,hr⟩ hw
  have hg : g 1 = d := by
    unfold g f
    rw [one_mul,show move L L (m.w ‖p‖ - L/10000) = station L d from hpos,
      station, add_sub_cancel_left]
  have hspeed : 0 < deriv g 1 := by
    have hf' : HasDerivAt f (deriv f 1) 1 :=
      (differentiableAt_of_deriv_ne_zero hf.ne').hasDerivAt
    have hm := ((move_deriv L L (f 1-L/10000)).differentiableAt.hasDerivAt.comp 1
      (hf'.sub_const (L/10000))).sub_const (Real.sqrt 3 * L)
    rw [show deriv g 1 = _ from hm.deriv]
    exact mul_pos (move_pos hL ⟨hL.le,le_rfl⟩ _) hf
  have hinside : ∀ᶠ k in 𝓝 (1:ℝ), station L (g k) < 4*L := by
    have hcont : ContinuousAt (fun k => station L (g k)) 1 :=
      continuousAt_const.add (differentiableAt_of_deriv_ne_zero hspeed.ne').continuousAt
    exact hcont.eventually (gt_mem_nhds (show station L (g 1) < 4*L by
      rw [hg]; linarith [station_small hL hd]))
  have heq : (fun k => normSq (complete hL he a t (spoke L (.inr p) k) - pole L))
      =ᶠ[𝓝 1] (fun k => (g k)^2 + η^2) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1),hr',hinside] with k hk hkr hki
    have hB : ‖k • p‖ ≤ L := by rw [scaled_norm hk]; exact hkr.1.le
    have hpos' : position L L η (k • p) = station L (g k) := by
      unfold g
      rw [position,scaled_norm hk,station,add_sub_cancel]
    rw [spoke,added_sq ha hL he ht hB hpos' hki,scaled_norm hk,
      show (fourth L η).R (k*‖p‖) = η from hkr.2]
  rw [heq.deriv_eq]
  exact square_speed (show 0 < g 1 by rw [hg]; linarith [hd.1]) hspeed η

/-- The squared distance has positive derivative on a smooth affine line
through every preimage. This verifies outward crossing on each sheet,
even for the non-affine reparametrization of the shortened diagonal. -/
theorem transverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) {x : Source Plane}
    (hs : normSq (complete hL he a t x - pole L) = d^2 + η^2) :
    0 < deriv (fun k => normSq (complete hL he a t (spoke L x k) - pole L)) 1 := by
  rcases x with ⟨i,p⟩|p
  · exact ordinary_speed hL he a ht hd i hs
  · exact diagonal_speed ha hL he ht hd hs

theorem port_transverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) {x : Source Plane}
    (hs : normSq (complete hL he a t x - pole L) = (L/3)^2) :
    0 < deriv (fun k => normSq (complete hL he a t (spoke L x k) - pole L)) 1 :=
  transverse ha hL he ht (cut_band hL he) (hs.trans (cut_spec hL he).2.2.1.symm)

/-- Coordinates on the component of the source containing x. -/
def component (x : Source Plane) (v : Plane) : Source Plane :=
  match x with
  | .inl (i,_) => .inl (i,v)
  | .inr _ => .inr v

def parameter : Source Plane → Plane
  | .inl (_,p) => p
  | .inr p => p

def radialVector (L : ℝ) : Source Plane → Plane
  | .inl (_,p) => p - center L
  | .inr p => p

def distanceSq (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ)
    (x : Source Plane) (v : Plane) :=
  normSq (complete hL he a t (component x v) - pole L)

private theorem distance_diff (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (x : Source Plane) :
    DifferentiableAt ℝ (distanceSq hL he a t x) (parameter x) := by
  rcases x with ⟨i,p⟩|p
  · let D := family hL (fine he)
    have hm : DifferentiableAt ℝ (D.movie t i) p :=
      ((D.movie_smooth i).differentiable (by simp) (t,p)).comp p
        (differentiableAt_const t |>.prodMk differentiableAt_id)
    have hh := hm.sub_const (pole L)
    exact ((hh.fst.pow 2).add (hh.snd.fst.pow 2)).add (hh.snd.snd.pow 2)
  · have hm : DifferentiableAt ℝ (fourthStage a L η t) p :=
      ((entire_smooth ha hL he).differentiable (by simp) (t,p)).comp p
        (differentiableAt_const t |>.prodMk differentiableAt_id)
    have heq : distanceSq hL he a t (.inr p) =
        (fun v => ‖fourthStage a L η t v - originAt L‖^2) :=
      funext (fun v => shift_sq L (fourthStage a L η t v))
    rw [heq]
    exact (hm.sub_const (originAt L)).norm_sq ℝ

theorem differential_positive (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) {x : Source Plane}
    (hs : normSq (complete hL he a t x - pole L) = d^2 + η^2) :
    0 < fderiv ℝ (distanceSq hL he a t x) (parameter x) (radialVector L x) := by
  have hf := (distance_diff ha hL he t x).hasFDerivAt
  have hs' := transverse ha hL he ht hd hs
  rcases x with ⟨i,p⟩|p
  · have hpath : HasDerivAt (fun k : ℝ => k • (p-center L) + center L) (p-center L) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).smul_const (p-center L)).add_const (center L)).congr_deriv
        (one_smul _ _)
    have hv := hf.comp_hasDerivAt_of_eq 1 hpath (by simp [parameter])
    exact hs'.trans_eq hv.deriv
  · have hpath : HasDerivAt (fun k : ℝ => k • p) p 1 :=
      ((hasDerivAt_id' (1 : ℝ)).smul_const p).congr_deriv (one_smul _ _)
    have hv := hf.comp_hasDerivAt_of_eq 1 hpath (by simp [parameter])
    exact hs'.trans_eq hv.deriv

/-- The sphere is a regular level on each complete source component. -/
theorem port_regular (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) {x : Source Plane}
    (hs : normSq (complete hL he a t x - pole L) = (L/3)^2) :
    Function.Surjective (fderiv ℝ (distanceSq hL he a t x) (parameter x)) := by
  let A := fderiv ℝ (distanceSq hL he a t x) (parameter x)
  have hp : 0 < A (radialVector L x) :=
    differential_positive ha hL he ht (cut_band hL he) (hs.trans (cut_spec hL he).2.2.1.symm)
  intro u
  refine ⟨(u / A (radialVector L x)) • radialVector L x,?_⟩
  change A _ = u
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne']

/-! ## The whole annulus and the original four disks -/

def annulusSq (L η : ℝ) := Icc ((L/4)^2 + η^2) ((L/2)^2 + η^2)

theorem two_sided (hL : 0 < L) (he : widthOK L η) :
    annulusSq L η ∈ 𝓝 ((L/3)^2) := by
  obtain ⟨hl,hu,hc,_⟩ := cut_spec hL he
  have hq : 0 < cutDistance L η := by linarith
  apply Icc_mem_nhds
  · rw [← hc]
    exact add_lt_add_left ((sq_lt_sq₀ (by positivity) hq.le).mpr hl) _
  · rw [← hc]
    exact add_lt_add_left ((sq_lt_sq₀ hq.le (by positivity)).mpr (by linarith)) _

theorem annulus_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (i : Fin 4) (X : FixedFoot.Point) :
    (normSq (X - pole L) ∈ annulusSq L η ∧ hits label (complete hL he a t) X i) ↔
    ∃ d, Band L d ∧ circle a L η d i X := by
  constructor
  · rintro ⟨⟨hl,hu⟩,hh⟩
    let d := Real.sqrt (normSq (X - pole L) - η^2)
    have hp : 0 ≤ d := Real.sqrt_nonneg _
    have hsq : d^2 = normSq (X - pole L) - η^2 :=
      Real.sq_sqrt (by linarith only [hl,sq_nonneg (L/4)])
    have hd : Band L d := ⟨(sq_le_sq₀ (by positivity) hp).mp (by linarith only [hl,hsq]),
      (sq_le_sq₀ hp (by positivity)).mp (by linarith only [hu,hsq])⟩
    exact ⟨d, hd, (complete_iff ha hL he ht hd i X).mp ⟨by linarith only [hsq],hh⟩⟩
  · rintro ⟨d,hd,hc⟩
    obtain ⟨hs,hh⟩ := (complete_iff ha hL he ht hd i X).mpr hc
    have hp : 0 < d := by linarith [hd.1]
    rw [hs]
    exact ⟨⟨add_le_add_left ((sq_le_sq₀ (by positivity) hp.le).mpr hd.1) _,
      add_le_add_left ((sq_le_sq₀ hp.le (by positivity)).mpr hd.2) _⟩,hh⟩

private theorem disk_lift (L : ℝ) {x : Source Plane} (h : interiorSource L x) :
    ∃ y : DiskSource L (FourDisk.Patch L), extendSource L (includeDisk y) = x := by
  rcases x with ⟨i,p⟩|p
  · exact ⟨.inl (i,⟨p,mem_closedBall_zero_iff.mpr (show ‖p‖ < 2*L from h).le⟩),rfl⟩
  · exact ⟨.inr ⟨p,mem_closedBall_zero_iff.mpr (show ‖p‖ < L from h).le⟩,rfl⟩

private theorem disk_label (y : DiskSource L (FourDisk.Patch L)) :
    label (extendSource L (includeDisk y)) = diskLabel y := by
  rcases y with ⟨i,p⟩|p <;> rfl

theorem disks_iff (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (hd : Band L d) (i : Fin 4) (X : FixedFoot.Point) :
    (normSq (X - pole L) = d^2 + η^2 ∧
      hits diskLabel (deformation hL he a t ∘ includeDisk (L := L)) X i) ↔
      circle a L η d i X := by
  rw [← complete_iff ha hL he ht hd]
  refine and_congr_right (fun hs => ?_)
  rw [← restrict_source]
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact ⟨extendSource L (includeDisk y),(disk_label y).trans hy,hy'⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := disk_lift L (forward ha hL he ht hd hs).2
    exact ⟨y,(disk_label y).symm.trans hx,rfl⟩

/-! ## Compatibility with the prescribed exterior axes -/

open MarkedTips.Exterior (arm distSq axis finalAxis)

def spatial (X : FixedFoot.Point) : MarkedTips.Exterior.Point :=
  ⟨X.1,X.2.1,X.2.2⟩

def axisLabel : Fin 4 → Option (Fin 3) := Fin.lastCases none some

/-- Use the very same axes as the exterior calculation, extending their
straight portions back through the cut. The diagonal parameter is based at O. -/
def core (a : Fin 3 → ℝ) (L z : ℝ) (i : Fin 4) : MarkedTips.Exterior.Point :=
  let k := axisLabel i
  axis L (finalAxis L MarkedBend.Cutoff.S (signs a))
    (k, match k with | none => station L z | some _ => z)

theorem core_start (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 4) :
    core a L (L/3) i =
      axis L (finalAxis L MarkedBend.Cutoff.S (signs a))
        (axisLabel i, MarkedTips.Exterior.start L (axisLabel i)) := by
  unfold core
  cases axisLabel i <;> rfl

private theorem arm_point (L z : ℝ) (i : Fin 3) :
    arm L z i = spatial (pole L + frame i (0,z)) := by
  rw [frame_place]
  fin_cases i <;> simp [arm,spatial,place]

theorem core_distance (ha : signOK a) (hL : 0 < L) {i : Fin 4}
    (hc : circle a L η d i X) {z : ℝ} (hz : Band L z) :
    distSq (spatial X) (core a L z i) = (d-z)^2 + η^2 := by
  induction i using Fin.lastCases with
  | cast i =>
    obtain ⟨v,hv,rfl⟩ := (circle_retained i).mp hc
    have he : core a L z i.castSucc = arm L z i := by
      simp only [core,axisLabel,Fin.lastCases_castSucc,axis]
    rw [he,arm_point]
    change normSq ((pole L + frame i (v,d)) - (pole L + frame i (0,z))) = _
    rw [add_sub_add_left_eq_sub,← map_sub]
    change normSq (frame i (v-0,d-z)) = _
    rw [sub_zero,frame_sq,hv]
  | last =>
    obtain ⟨n,hn,hR,rfl⟩ := circle_added.mp hc
    have he : core a L z (Fin.last 3) = point (improved a L 1 (station L z)) := by
      simp only [core,axisLabel,Fin.lastCases_last,axis,← axis_eq,Function.comp_apply]
    rw [he,inner_center a hL (Or.inr rfl) (by linarith [station_small hL hz])]
    change distSq (point (originAt L + (d • dir a 1 + n))) _ = _
    rw [point_distSq,add_sub_add_left_eq_sub,
      show d • dir a 1 + n - z • dir a 1 = (d-z) • dir a 1 + n by rw [sub_smul]; abel,
      norm_add_sq_real,norm_smul,dir_unit ha,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_comm,inner_smul_right,hn,hR]
    ring

/-- Every point of the sleeve lies within L/5 of its own core port. This
uses the full interval [L/4,L/2], including its larger outside half. -/
theorem near_core_port (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hd : Band L d) {i : Fin 4} (hc : circle a L η d i X) :
    distSq (spatial X) (core a L (L/3) i) < (L/5)^2 := by
  rw [core_distance ha hL hc ⟨by linarith,by linarith⟩]
  have hb : (d-L/3)^2 ≤ (L/6)^2 := sq_le_sq' (by linarith [hd.1]) (by linarith [hd.2])
  nlinarith only [hb,(sq_le_sq₀ he.1.le (by positivity)).mpr he.2,sq_pos_of_pos hL]

/-- Every label contributes its entire circle. Each circle point has one
preimage in the complete chart, in the interior of the corresponding
working disk, where the distance-squared differential is onto. -/
theorem four_ports (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) (i : Fin 4) :
    (∃ X, circle a L η (cutDistance L η) i X) ∧
    ∀ X, circle a L η (cutDistance L η) i X ↔
      normSq (X - pole L) = (L/3)^2 ∧
      distSq (spatial X) (core a L (L/3) i) < (L/5)^2 ∧
      ∃ x : Source Plane, label x = i ∧ complete hL he a t x = X ∧ interiorSource L x ∧
        (∀ y, complete hL he a t y = X → y = x) ∧
        Function.Surjective (fderiv ℝ (distanceSq hL he a t x) (parameter x)) := by
  refine ⟨circle_nonempty a L _ he.1.le i, ?_⟩
  intro X
  constructor
  · intro hc
    have hs := ((port_iff ha hL he ht i X).mpr hc).1
    have hd := cut_band hL he
    obtain ⟨x,hl,hi,hx,hu⟩ := unique_preimage ha hL he ht hd hc
    exact ⟨hs,near_core_port ha hL he hd hc,x,hl,hx,hi,hu,
      port_regular ha hL he ht (by rw [hx,hs])⟩
  · rintro ⟨hs,_,x,hl,hx,_⟩
    exact (port_iff ha hL he ht i X).mp ⟨hs,x,hl,hx⟩

end ChartMovie.Sleeves
end

#print axioms ChartMovie.Sleeves.cut_spec
#print axioms ChartMovie.Sleeves.station_exists
#print axioms ChartMovie.Sleeves.retained_reverse
#print axioms ChartMovie.Sleeves.added_reverse
#print axioms ChartMovie.Sleeves.complete_iff
#print axioms ChartMovie.Sleeves.disks_iff
#print axioms ChartMovie.Sleeves.port_iff
#print axioms ChartMovie.Sleeves.two_sided
#print axioms ChartMovie.Sleeves.annulus_iff
#print axioms ChartMovie.Sleeves.unique_preimage
#print axioms ChartMovie.Sleeves.port_transverse
#print axioms ChartMovie.Sleeves.port_regular
#print axioms ChartMovie.Sleeves.core_start
#print axioms ChartMovie.Sleeves.core_distance
#print axioms ChartMovie.Sleeves.four_ports
