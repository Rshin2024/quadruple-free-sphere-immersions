import Assembly

/-!
# Smoothness and rank of the four actual patch maps

Uses the very same clocks and parametrizations as ChartMovie.no_quadruple.
The chart has no global surface or outside gluing in its statement.
-/
noncomputable section
open Set Filter Metric MarkedBend MarkedDisks MarkedProfile
open MarkedBendBridge.Shorten
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie
variable {L η s t α r : ℝ} {a : Fin 3 → ℝ} {p : Plane}

theorem flat_regular (ha : signOK a) (L : ℝ) (z : Plane × ℝ) :
    Function.Injective (fderiv ℝ (ray a L 0) z) := by
  have hr : ray a L 0 = flatChart a := funext (flat_ray ha _)
  rw [hr]
  let f : (Plane × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (MarkedFrame.ν a 0) +
      (MarkedFrame.straight a 0).toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ Plane ℝ)
  have he : flatChart a = ⇑f := rfl
  rw [he,f.fderiv]
  exact flatChart_injective ha

theorem shift_smooth (L s α : ℝ) : ContDiff ℝ ∞ (shifted L s α) :=
  contDiff_fst.prodMk ((move_smooth L).comp
    (contDiff_const.prodMk (contDiff_snd.sub contDiff_const)))

theorem shift_regular (hL : 0 < L) (hs : s ∈ Icc 0 L) (α : ℝ) (z : Plane × ℝ) :
    Function.Injective (fderiv ℝ (shifted L s α) z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hx : HasDerivAt (fun t : ℝ => z.1 + t • w.1) w.1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w.1).const_add z.1).congr_deriv (one_smul _ _)
  have hq : HasDerivAt (fun t : ℝ => z.2 + t * w.2) w.2 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const w.2).const_add z.2).congr_deriv (one_mul _)
  have hd := ((shift_smooth L s α).differentiable (by simp) z).hasFDerivAt
  have hk := (hd.comp_hasDerivAt_of_eq 0 (hx.prodMk hq) (by simp)).congr_deriv hw
  have hd' := (move_deriv L s (z.2 + 0 * w.2 - zPole L α)).comp 0 (hq.sub_const (zPole L α))
  have eq := (hx.prodMk hd').unique hk
  have h1 : w.1 = 0 := congrArg Prod.fst eq
  have h2 : (1 + Real.sqrt 3 * s * deriv (taper L) (z.2 + 0 * w.2 - zPole L α)) * w.2 = 0 :=
    congrArg Prod.snd eq
  rw [← (move_deriv L s _).deriv] at h2
  exact Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left (move_pos hL hs _).ne')

theorem ray_regular (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 L) (hc : r=0 ∨ α=1) (hp : ‖p‖ ≤ L) :
    Function.Injective (fderiv ℝ (ray a L r)
      (shifted L s α (revolve (starting L η α) p))) := by
  rcases hc with h|h
  · subst r; exact flat_regular ha _ _
  subst α
  apply MarkedFrame.chart_regular ha hL hr
  rw [last_meridian]
  have hz : zPole L 1 = L/10000 := by simp [zPole,mix]
  unfold shifted
  rw [hz]
  exact FourDisk.allowed (actual ha L r) (bell_ok hL he) hp (FourDisk.concrete_slide hL hs)

theorem bend_clock (t : ℝ) : bendTime t = 0 ∨ bypassTime t = 1 := by
  rcases le_total t (-1) with h|h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

theorem fourth_rank (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (hp : ‖p‖ ≤ L) :
    Function.Injective (fderiv ℝ (fourthStage a L η t) p) := by
  let m := starting L η (bypassTime t)
  have hm : Profile m _ L := starting_ok hL he (unit_step _)
  have ht := (clock_active hL t).height
  have hR := ray_regular ha hL he (unit_step (t+1)) ht (bend_clock t) hp
  have hS := shift_regular hL ht (bypassTime t) (revolve m p)
  have hM := hm.full_rank hp
  have hd := (hm.smooth hp).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (ray a L (bendTime t)) (shifted L (rise L t)
      (bypassTime t) (revolve m p)) :=
    (MarkedFrame.chart_slice_smooth ha L (bendTime t)).differentiable (by simp) _
  have hs := (shift_smooth L (rise L t) (bypassTime t)).differentiable (by simp) (revolve m p)
  change Function.Injective (fderiv ℝ (ray a L (bendTime t) ∘
    shifted L (rise L t) (bypassTime t) ∘ revolve m) p)
  rw [fderiv_comp p hr (hs.comp p hd),fderiv_comp p hs hd]
  exact hR.comp (hS.comp hM)

theorem time_smooth (hL : 0 < L) (he : widthOK L η)
    (ha : signOK a) (t : ℝ) (hp : ‖p‖ ≤ L) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => fourthStage a L η z.1 z.2) (t,p) := by
  let u : ℝ × Plane → Plane × ℝ :=
    fun z => revolve (starting L η (bypassTime z.1)) z.2
  have hA : ContDiff ℝ ∞ (fun z : ℝ × Plane => bypassTime z.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)
  have hB : ContDiff ℝ ∞ (fun z : ℝ × Plane => bendTime z.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)
  have hS : ContDiff ℝ ∞ (fun z : ℝ × Plane => rise L z.1) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hU : ContDiffAt ℝ ∞ u (t,p) := by
    have h1 := ((flat_ok hL).smooth hp).comp (f := Prod.snd) (t,p) contDiffAt_snd
    have h2 := ((bell_ok hL he).round.profile.smooth hp).comp (f := Prod.snd) (t,p) contDiffAt_snd
    unfold u
    simp_rw [starting, revolve_blend]
    exact ((contDiffAt_const.sub hA.contDiffAt).smul h1).add (hA.contDiffAt.smul h2)
  have hZ : ContDiff ℝ ∞ (fun z : ℝ × Plane => zPole L (bypassTime z.1)) :=
    ((contDiff_const.sub hA).mul contDiff_const).add (hA.mul contDiff_const)
  have hQ : ContDiffAt ℝ ∞ (fun z : ℝ × Plane =>
      shifted L (rise L z.1) (bypassTime z.1) (u z)) (t,p) :=
    hU.fst.prodMk ((move_smooth L).contDiffAt.comp (t,p)
      (hS.contDiffAt.prodMk (hU.snd.sub hZ.contDiffAt)))
  exact (MarkedFrame.chart_smooth ha L).contDiffAt.comp (t,p) (hB.contDiffAt.prodMk hQ)

theorem stage_inj (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ) :
    InjOn (fourthStage a L η t) (closedBall 0 L) := by
  have h := clock_active hL t
  intro p hp p' hp' heq
  have same : surface a L η (bypassTime t) (bendTime t) (rise L t) ⟨p,hp⟩ =
      surface a L η (bypassTime t) (bendTime t) (rise L t) ⟨p',hp'⟩ :=
    congrArg FourDisk.coords heq
  rcases le_total t (-1) with k|k
  · rw [show rise L t = 0 by simp [rise,Real.smoothTransition.zero_of_nonpos
        (by linarith : t ≤ 0)], show bendTime t = 0 by exact Real.smoothTransition.zero_of_nonpos (by linarith)] at same
    exact congrArg Subtype.val (bypass_inj ha hL he (unit_step _) same)
  · rw [show bypassTime t = 1 by exact Real.smoothTransition.one_of_one_le (by linarith)] at same
    have eq : surface a L η 1 (bendTime t) (rise L t) =
        FourDisk.fourth (actual ha L (bendTime t)) (move L (rise L t)) (bell L η) := by
      funext x
      rw [surface,cap_eq ha]
      rfl
    rw [eq] at same
    exact congrArg Subtype.val (FourDisk.distinct _ ha (unit_step _) (bell_ok hL he)
      (FourDisk.concrete_slide hL h.height) same)

theorem flat_norm (ha : signOK a) (p : Plane) (q : ℝ) :
    ‖flatChart a (p,q)‖^2 = q^2 + ‖p‖^2 := by
  change ‖q • MarkedFrame.ν a 0 + MarkedFrame.straight a 0 p‖^2 = _
  have hv : ⟪MarkedFrame.straight a 0 p, MarkedFrame.ν a 0⟫ = 0 :=
    MarkedFrame.straight_normal ha 0 p
  rw [norm_add_sq_real,norm_smul,MarkedFrame.unit ha, mul_one, Real.norm_eq_abs,
    sq_abs,LinearIsometry.norm_map, real_inner_comm, inner_smul_right, hv]
  ring

def rimQ (L t : ℝ) := 20*L*(2*bypassTime t-1)
def standard (a : Fin 3 → ℝ) (L t : ℝ) (p : Plane) : E := flatChart a (p,rimQ L t)

theorem rim_end {L t : ℝ} (h : bypassTime t = 1) : rimQ L t = 20*L := by
  simp [rimQ,h]; ring

theorem inner_alternative (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (hp : ‖p‖ ≤ L) :
    ‖fourthStage a L η t p‖ ≤ 7*L ∧ bypassTime t = 1 ∨
    ∃ y : Plane × ℝ, ‖y.1‖ ≤ L ∧ |y.2| ≤ 20*L ∧ fourthStage a L η t p = flatChart a y := by
  let α := bypassTime t
  let m := starting L η α
  let z := revolve m p
  let S := shifted L (rise L t) α z
  have ht := clock_active hL t
  have hα : α ∈ Icc (0:ℝ) 1 := unit_step _
  have hm : Profile m (L/10000/4) L := starting_ok hL he hα
  have hw : m.w L = α*(20*L+L/10000) := by
    have h := (bell_ok hL he).depth
    simp [m,starting,blend,flat,graph,mix,h]
  have hy : ‖S.1‖ ≤ L := by
    change ‖(revolve m p).1‖ ≤ L
    rw [hm.image_radius hp]
    rcases (norm_nonneg p).eq_or_lt with k|k
    · rw [← k,hm.radius_zero]; exact hL.le
    rcases hp.eq_or_lt with j|j
    · rw [j,hm.collar.self_of_nhds.1]
    exact (hm.bounds _ ⟨k,j⟩).2.le
  have hz : |S.2| ≤ 20 * L := by
    let Q := m.w ‖p‖ - zPole L α
    have ht' : Q ∈ Icc (-(20*L)) (20*L) := by
      have hlo := hm.depth_nonneg ⟨norm_nonneg _,hp⟩
      have hhi := hm.monotone ⟨norm_nonneg _,hp⟩ ⟨hL.le,le_rfl⟩ hp
      rw [hw] at hhi
      unfold Q zPole mix
      constructor <;> nlinarith only [hα.1,hα.2,hL,hlo,hhi]
    change |move L (rise L t) Q| ≤ 20 * L
    have hmono := (move_strict hL ht.height).monotone
    have hk := hmono ht'.2
    have hj := hmono ht'.1
    rw [move_last (t:=20*L) hL (by linarith) _] at hk
    rw [move_first (t:= -(20*L)) hL (by linarith) _] at hj
    unfold MarkedBendBridge.station at hj
    exact abs_le.mpr ⟨by linarith [mul_nonneg (Real.sqrt_nonneg 3) ht.height.1],hk⟩
  change ‖ray a L (bendTime t) S‖ ≤ 7*L ∧ α = 1 ∨
    ∃ y : Plane × ℝ, ‖y.1‖ ≤ L ∧ |y.2| ≤ 20*L ∧ ray a L (bendTime t) S = flatChart a y
  rcases bend_clock t with h|h
  · right; exact ⟨S,hy,hz,by rw [h,flat_ray ha]⟩
  rcases le_or_gt (6*L) S.2 with hq|hq
  · right
    exact ⟨S,hy,hz,MarkedFrame.outer_fixed ha hL hq _ _⟩
  left
  refine ⟨?_,h⟩
  have hl : -(L / 10000) ≤ S.2 := by
    have H := FourDisk.slide_lower (bell_ok hL he) hp (FourDisk.concrete_slide hL ht.height)
    dsimp only [S,z,m,α]
    rw [h,last_meridian,shifted,show zPole L 1=L/10000 by simp [zPole,mix]]
    exact H
  unfold ray
  refine (norm_add_le _ _).trans ?_
  rw [EntireStem.raynorm ha,LinearIsometry.norm_map]
  have hx : |S.2| ≤ 6*L := abs_le.mpr ⟨by linarith,hq.le⟩
  linarith

theorem inner_bound (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (hp : ‖p‖ ≤ L) : ‖fourthStage a L η t p‖ ≤ 21*L := by
  rcases inner_alternative ha hL he t hp with h|⟨⟨y,q⟩,hy,hq,h⟩
  · linarith [h.1]
  rw [h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [flat_norm ha]
  nlinarith only [sq_le_sq' (abs_le.mp hq).1 (abs_le.mp hq).2,
    (sq_le_sq₀ (norm_nonneg y) hL.le).mpr hy, sq_nonneg L]

end ChartMovie
end
#print axioms ChartMovie.time_smooth
#print axioms ChartMovie.fourth_rank
#print axioms ChartMovie.stage_inj
#print axioms ChartMovie.inner_bound
