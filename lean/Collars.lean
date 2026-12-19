import Assembly

/-!
# Parametrized collars and endpoints of the timed deformation

The fourth sheet matches a translating plane on a common open collar
for every time, including the instant when the plane passes the
origin. At the terminal time the local count uses the preimages of the
same deformation, on both the four closed disks and the larger source
with full retained planes.
-/

noncomputable section
namespace ChartMovie
open Set Metric Filter MarkedBend MarkedDisks MarkedProfile
open MarkedBendBridge.Shorten
open scoped Topology RealInnerProductSpace

variable {a : Fin 3 → ℝ} {L η t : ℝ} {p : Plane}

/-- On the outer annulus the blended meridian has unchanged radial
parameter. Its height relative to the translating pole is affine in α. -/
theorem starting_outer (hL : 0 < L) (he : widthOK L η) (α : ℝ)
    (hp : L/2 + 2*η ≤ ‖p‖) :
    (revolve (starting L η α) p).1 = p ∧
    (revolve (starting L η α) p).2 - zPole L α = 20*L*(2*α-1) := by
  have hbell : (bell L η).R ‖p‖ = ‖p‖ ∧ (bell L η).w ‖p‖ = 20*L + L/10000 :=
    (MarkedRound.fourth_sizes hL he).flat hp
  constructor
  · apply radial_identity
    change mix α ‖p‖ ((bell L η).R ‖p‖) = ‖p‖
    rw [hbell.1, mix_self]
  · change mix α ((flat L).w ‖p‖) ((bell L η).w ‖p‖) - zPole L α = _
    rw [hbell.2]
    simp only [flat, graph, zero_mul, sub_zero, zPole, mix]
    ring

/-- Exact pointwise agreement even beyond the rim. During the bypass
the ray is straight. Once bending starts, the rim is at station 20L,
past both the bending region and the shortening region. -/
theorem fourth_outer (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ)
    (hp : L/2 + 2*η ≤ ‖p‖) :
    fourthStage a L η t p = flatChart a (p,20*L*(2*bypassTime t-1)) := by
  obtain ⟨hx,hz⟩ := starting_outer hL he (bypassTime t) hp
  rw [fourthStage,cap,shifted,hx,hz]
  rcases le_total t (-1) with ht|ht
  · have hr : bendTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hs : rise L t = 0 := by
      simp [rise,Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
    rw [hr,hs,move_zero,flat_ray ha]
  · have hb : bypassTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hb,show 20*L*(2*1-1) = 20*L by ring,move_last hL (by linarith)]
    exact MarkedFrame.outer_fixed ha hL (by linarith) _ _

theorem fourth_collar (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ∀ᶠ q in 𝓝 L, ∀ t : ℝ, ∀ p : Plane, ‖p‖ = q →
      fourthStage a L η t p = flatChart a (p,20*L*(2*bypassTime t-1)) := by
  filter_upwards [lt_mem_nhds (by linarith [he.2] : L/2 + 2*η < L)] with q hq
  intro t p hp
  exact fourth_outer ha hL he t (hp.symm ▸ hq.le)

theorem fourth_before (ha : signOK a) (L η : ℝ) (ht : t ≤ -2) (p : Plane) :
    fourthStage a L η t p = flatChart a (p,-(20*L)) := by
  have hb : bypassTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr : bendTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs : rise L t = 0 := by
    simp [rise,Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
  have hm : starting L η 0 = flat L := by simp [starting,blend,mix]
  have hx : (revolve (flat L) p).1 = p := radial_identity rfl
  have hz : (revolve (flat L) p).2 = 0 := by simp [revolve,flat,graph]
  rw [fourthStage,cap,hb,hr,hs,flat_ray ha,plain,hm,hx,hz]
  simp [zPole,mix]

theorem fourth_after (ha : signOK a) (L η : ℝ) (ht : 1 ≤ t) :
    fourthStage a L η t =
      MarkedRound.fourthMap a (MarkedFrame.frame a L 1) L L η := by
  have hb : bypassTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hr : bendTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hs : rise L t = L := by simp [rise, Real.smoothTransition.one_of_one_le ht]
  rw [fourthStage,hb,hr,hs,cap_eq ha]
  rfl

/-- At the end of the bypass the entire inner cap follows the specified
ambient rotation throughout the bending stage. -/
theorem bend_rigid (ha : signOK a) (hL : 0 < L) (η : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 0) (p : Plane)
    (hp : FourDisk.pos (bell L η) L p ≤ 4*L) :
    fourthStage a L η t p =
      MarkedFrame.lift a (bendTime t) (fourthStage a L η (-1) p) := by
  have eq {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
      fourthStage a L η u p = ray a L (bendTime u)
        ((revolve (bell L η) p).1,FourDisk.pos (bell L η) L p) := by
    have hb : bypassTime u = 1 := Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    have hs : rise L u = 0 := by simp [rise,Real.smoothTransition.zero_of_nonpos hu.2]
    rw [fourthStage,cap,hb,hs,plain,last_meridian,show zPole L 1 = L / 10000 by simp [zPole,mix]]
    rfl
  have hr : bendTime (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  rw [eq ht,eq ⟨le_rfl,by norm_num⟩,hr,flat_ray ha]
  exact MarkedFrame.inner_rigid ha hL hp _ _

/-- Shortening the straight stem does not spin the normal frame. -/
theorem frame_move (ha : signOK a) (hL : 0 < L) {s : ℝ} (hs : s ∈ Icc 0 L) (q : ℝ) :
    MarkedFrame.frame a L 1 (move L s q) = MarkedFrame.frame a L 1 q := by
  rcases le_or_gt (3*L) q with hq|hq
  · rw [move_last hL (by linarith)]
  have hm := (move_compare hL hs q).2.mpr hq
  rw [MarkedFrame.frame_inner ha hL (by linarith : move L s q ≤ 4*L),
    MarkedFrame.frame_inner ha hL (by linarith : q ≤ 4*L)]

/-- The time-dependent fourth disk on the extraction interval agrees
pointwise with transport on the initial section, including its frame. -/
theorem fourth_carry (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 0 ≤ t) (p : FourDisk.Patch L) :
    fourthStage a L η t p.val = carry (rise L t)
      (MarkedRound.slice hL he ⟨le_rfl,hL.le⟩ (MarkedFrame.frame_normal ha L 1) p) := by
  have hb : bypassTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hr : bendTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [fourthStage,hb,hr,cap_eq ha]
  let q := FourDisk.pos (bell L η) L p.val
  let v := (revolve (bell L η) p.val).1
  change improved a L 1 (move L (rise L t) q) +
      MarkedFrame.frame a L 1 (move L (rise L t) q) v =
    improved a L 1 (move L (rise L t) (move L 0 q)) +
      MarkedFrame.frame a L 1 (move L 0 q) v
  rw [move_zero,frame_move ha hL (clock_active hL t).height]

/-- The cap translates rigidly through station L/8 and the outer part
is fixed from station 23L/8, covering a neighborhood of station 3L. -/
theorem fourth_shorten (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 0 ≤ t) (p : FourDisk.Patch L) :
    (FourDisk.pos (bell L η) L p.val ≤ L/8 →
      fourthStage a L η t p.val = MarkedBendBridge.originAt (rise L t) +
        fourthStage a L η 0 p.val) ∧
    (23*L/8 ≤ FourDisk.pos (bell L η) L p.val →
      fourthStage a L η t p.val = fourthStage a L η 0 p.val) := by
  let u := MarkedRound.slice hL he ⟨le_rfl,hL.le⟩ (MarkedFrame.frame_normal ha L 1) p
  have hu : u.val.1 = FourDisk.pos (bell L η) L p.val := move_zero L _
  have hz : rise L 0 = 0 := by simp [rise]
  rw [fourth_carry ha hL he ht, fourth_carry ha hL he le_rfl, hz, carry_initial]
  exact ⟨fun hp => carry_translates hL (clock_active hL t).height u (hu.trans_le hp),
    fun hp => carry_fixed hL u (hp.trans_eq hu.symm) _⟩

/-- Each retained plane has its own fixed uniform collar at radius 2L. -/
theorem retained_outer (D : Family L) (t : ℝ) (i : Fin 3) (hp : 7*L/4 ≤ ‖p‖) :
    D.movie t i p = original i p := by
  have h := clock_active D.positive t
  have hc : ‖center (rise L t)‖ ≤ 3*L/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith [D.positive] : 0 ≤ 3*L/2)).mp
    rw [plane_norm,center_apply,center_apply]
    linarith [(sq_le_sq₀ h.height.1 D.positive.le).mpr h.height.2,sq_nonneg L]
  apply D.fixed h i
  have hu : ‖p‖ ≤ ‖p - center (rise L t)‖ + ‖center (rise L t)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (p - center (rise L t)) (center (rise L t))
  linarith [D.positive]

theorem retained_collar (D : Family L) :
    ∀ᶠ q in 𝓝 (2*L), ∀ t : ℝ, ∀ i : Fin 3, ∀ p : Plane, ‖p‖ = q →
      D.movie t i p = original i p := by
  filter_upwards [lt_mem_nhds (by linarith [D.positive] : 7*L/4 < 2*L)] with q hq
  intro t i p hp
  exact retained_outer D t i (hp.symm ▸ hq.le)

theorem retained_before (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : t ≤ 0) (i : Fin 3) (p : Plane) :
    deformation hL he a t (.inl (i,p)) = original i p :=
  congrFun ((MarkedRound.family hL (fine he)).before ht i) p

theorem added_before (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : t ≤ -2) (p : FourDisk.Patch L) :
    deformation hL he a t (.inr p) = FourDisk.coords (flatChart a (p.val,-(20*L))) :=
  congrArg FourDisk.coords (fourth_before ha L η ht p.val)

/-- The explicit round formula is valid on the full retained source
plane because its meridian is already flat beyond its rim. -/
theorem retained_after (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) (i : Fin 3) (p : Plane) :
    deformation hL he a t (.inl (i,p)) =
      disk i L (MarkedRound.model (L/100) η (L/10) L) p := by
  let D := MarkedRound.family hL (fine he)
  change D.movie t i p = _
  rw [D.after ht i]
  rcases le_total ‖p - center L‖ (2*(L/10)) with hp|hp
  · rw [← D.end_arc i]
    exact D.terminal i p hp
  obtain ⟨hR,hw⟩ := extend_outside (D.round i).profile hp
  have hf := MarkedRound.retained_sizes hL (fine he i)
  obtain ⟨hR',hw'⟩ := hf.flat (hf.rim.le.trans hp)
  exact (disk_flat hR (hw.trans (D.height i)) i).trans
    (disk_flat (m := D.m i) (p := p) (s := L) hR' hw' i).symm

theorem added_after (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 1 ≤ t) (p : FourDisk.Patch L) :
    deformation hL he a t (.inr p) =
      MarkedRound.fourthPatch a (MarkedFrame.frame a L 1) L L η p :=
  congrArg FourDisk.coords (congrFun (fourth_after ha L η ht) p.val)

theorem deformation_after (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) :
    deformation hL he a t = (MarkedRound.family hL (fine he)).union L 1
      (MarkedRound.fourthPatch a (MarkedFrame.frame a L 1) L L η) := by
  funext x
  rcases x with ⟨i,p⟩|p
  · change (MarkedRound.family hL (fine he)).patch (rise L t) (turn t) i p =
      (MarkedRound.family hL (fine he)).patch L 1 i p
    simp [rise,turn,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1)]
  · exact added_after ha hL he (by linarith) p

/-- Local count on the four closed source disks. -/
theorem endpoint_eight_disks (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) :
    {X | normSq (X - pole L) ≤ (L/3)^2 ∧
      MarkedRound.ThreeAt (deformation hL he a t ∘ includeDisk (L := L)) X}.ncard = 8 := by
  rw [deformation_after ha hL he ht]
  exact MarkedRound.eight_preimages ha hL (fine he) he (MarkedFrame.frame_normal ha L 1)

/-- No point outside a retained disk can contribute a preimage in the
terminal free ball. The statement holds even during the motion. -/
theorem free_ball_source (hL : 0 < L) (he : widthOK L η)
    (a : Fin 3 → ℝ) (t : ℝ) (x : Source (FourDisk.Patch L))
    (hx : normSq (deformation hL he a t x - pole L) ≤ (L/3)^2) :
    ∃ y : DiskSource L (FourDisk.Patch L), includeDisk y = x := by
  rcases x with ⟨i,p⟩|p
  · by_cases hp : ‖p‖ ≤ 2*L
    · exact ⟨.inl (i,⟨p,mem_closedBall_zero_iff.mpr hp⟩),rfl⟩
    have hfix : deformation hL he a t (.inl (i,p)) = original i p :=
      (MarkedRound.family hL (fine he)).fixed_boundary (clock_active hL t) i
        (le_of_not_ge hp)
    rw [hfix] at hx
    exfalso
    fin_cases i <;> simp [normSq,original,place,pole] at hx <;>
      linarith [sq_nonneg (p 0 - L),sq_nonneg (p 1 - L),sq_pos_of_pos hL]
  · exact ⟨.inr p,rfl⟩

theorem free_ball_triples (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (t : ℝ) {X : FixedFoot.Point} (hx : normSq (X - pole L) ≤ (L/3)^2) :
    MarkedRound.ThreeAt (deformation hL he a t) X ↔
      MarkedRound.ThreeAt (deformation hL he a t ∘ includeDisk (L := L)) X := by
  constructor
  · rintro ⟨u,hu,huX⟩
    choose v hv using fun i => free_ball_source hL he a t (u i) (by rw [huX]; exact hx)
    refine ⟨v, ?_, fun i => ?_⟩
    · intro i j hij
      apply hu
      rw [← hv i,← hv j,hij]
    · rw [Function.comp_apply,hv,huX]
  · rintro ⟨u,hu,huX⟩
    exact ⟨includeDisk ∘ u,include_injective.comp hu,huX⟩

/-- Exactly eight spatial points in the closed free ball have three
distinct preimages at the endpoint. This uses the full source of the
no-quadruple theorem, including the exteriors of all retained disks. -/
theorem endpoint_eight (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) :
    {X | normSq (X - pole L) ≤ (L/3)^2 ∧
      MarkedRound.ThreeAt (deformation hL he a t) X}.ncard = 8 := by
  rw [← endpoint_eight_disks ha hL he ht]
  congr 1
  ext X
  exact and_congr_right fun hx => free_ball_triples hL he a t hx

/-- At least two retained tips meet at each local triple. Their
intersection lies on the spherical parts, strictly inside the ball. -/
theorem endpoint_triple_bound (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) {X : FixedFoot.Point} (hx : normSq (X - pole L) ≤ (L/3)^2)
    (h3 : MarkedRound.ThreeAt (deformation hL he a t) X) :
    normSq (X - pole L) ≤ (2*(L/100))^2 := by
  have hd := (free_ball_triples hL he a t hx).mp h3
  rw [deformation_after ha hL he ht] at hd
  let D := MarkedRound.family hL (fine he)
  have h := (MarkedRound.translate_locus ha hL he (MarkedFrame.frame_normal ha L 1)
    D (X - pole L)).mpr (by rw [add_sub_cancel]; exact ⟨hx,hd⟩)
  have hρ : 0 < L/100 := by positivity
  have tips (i : Fin 3) : MarkedTips.TipPatch (L/100) (MarkedRound.localTip D i) :=
    MarkedRound.localTip_good hL (fine he) i
  generalize X - pole L = Y at h ⊢
  obtain ⟨x,y,z⟩ := Y
  change MarkedTips.sqLen x y z ≤ (2*(L/100))^2
  rcases h with ((⟨hx,hy,_⟩ | ⟨hx,hy,_⟩) | (⟨hy,hz,_⟩ | ⟨hz,hx,_⟩))
  · exact MarkedTips.tip_in_double_radius hρ
      ((MarkedTips.trimmed_pair_iff hρ (tips 0) (tips 1)).mp ⟨hx,hy⟩).1
  · exact MarkedTips.tip_in_double_radius hρ
      ((MarkedTips.trimmed_pair_iff hρ (tips 0) (tips 1)).mp ⟨hx,hy⟩).1
  · rw [show MarkedTips.sqLen x y z = MarkedTips.sqLen y z x by unfold MarkedTips.sqLen; ring]
    exact MarkedTips.tip_in_double_radius hρ
      ((MarkedTips.trimmed_pair_iff hρ (tips 1) (tips 2)).mp ⟨hy,hz⟩).1
  · rw [show MarkedTips.sqLen x y z = MarkedTips.sqLen z x y by unfold MarkedTips.sqLen; ring]
    exact MarkedTips.tip_in_double_radius hρ
      ((MarkedTips.trimmed_pair_iff hρ (tips 2) (tips 0)).mp ⟨hz,hx⟩).1

theorem endpoint_eight_open (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) :
    {X | normSq (X - pole L) < (L/3)^2 ∧
      MarkedRound.ThreeAt (deformation hL he a t) X}.ncard = 8 := by
  rw [← endpoint_eight ha hL he ht]
  congr 1
  ext X
  constructor
  · rintro ⟨hx,h3⟩
    exact ⟨hx.le,h3⟩
  · rintro ⟨hx,h3⟩
    exact ⟨(endpoint_triple_bound ha hL he ht hx h3).trans_lt
      ((sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith)),h3⟩

/-- The count is genuinely local. The original triple at zero is still
present, outside the terminal ball, on the very same source. -/
theorem endpoint_exterior_triple (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (ht : 2 ≤ t) :
    (L/3)^2 < normSq ((0 : FixedFoot.Point) - pole L) ∧
    MarkedRound.ThreeAt (deformation hL he a t) 0 := by
  constructor
  · simp [normSq,pole]
    linarith [sq_pos_of_pos hL]
  · refine ⟨fun i => .inl (i,0), fun i j hij => congrArg Prod.fst (Sum.inl.inj hij), ?_⟩
    intro i
    have hc : L/10 + 2*η ≤ ‖(0 : Plane) - center L‖ := by
      rw [zero_sub,norm_neg]
      have hu : L ≤ ‖center L‖ := by
        simpa [Real.norm_eq_abs,abs_of_pos hL] using PiLp.norm_apply_le (center L) (0 : Fin 2)
      linarith [he.2]
    obtain ⟨hR,hw⟩ := (MarkedRound.retained_sizes hL (fine he i)).flat hc
    rw [retained_after hL he a ht]
    rw [disk_flat (m := MarkedRound.model (L/100) η (L/10) L) (s := L) (p := 0) hR hw]
    fin_cases i <;> rfl

theorem endpoint_not_eight_global (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : 2 ≤ t) :
    {X | MarkedRound.ThreeAt (deformation hL he a t) X}.ncard ≠ 8 := by
  let small := {X | normSq (X - pole L) ≤ (L/3)^2 ∧
    MarkedRound.ThreeAt (deformation hL he a t) X}
  let big := {X | MarkedRound.ThreeAt (deformation hL he a t) X}
  obtain ⟨hout,h3⟩ := endpoint_exterior_triple hL he a ht
  have hsub : small ⊂ big := ⟨fun _ hx => hx.2, fun h => hout.not_ge (h h3).1⟩
  intro h
  have hfin : big.Finite := Set.finite_of_ncard_ne_zero (by unfold big; rw [h]; decide)
  have hh := Set.ncard_lt_ncard hsub hfin
  exact (endpoint_eight ha hL he ht).not_lt (hh.trans_eq h)

end ChartMovie
end

#print axioms ChartMovie.fourth_collar
#print axioms ChartMovie.fourth_before
#print axioms ChartMovie.fourth_after
#print axioms ChartMovie.bend_rigid
#print axioms ChartMovie.fourth_shorten
#print axioms ChartMovie.retained_collar
#print axioms ChartMovie.retained_before
#print axioms ChartMovie.retained_after
#print axioms ChartMovie.deformation_after
#print axioms ChartMovie.endpoint_eight
#print axioms ChartMovie.endpoint_eight_open
#print axioms ChartMovie.endpoint_not_eight_global
