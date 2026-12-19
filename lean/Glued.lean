import Movie
import Collars

/-! # The four entire sheets of the straightened chart -/
noncomputable section
open Set Filter Metric MarkedBend MarkedDisks MarkedProfile
open MarkedBendBridge.Shorten
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie
variable {L η t : ℝ} {a : Fin 3 → ℝ} {p p' : Plane}

theorem outer_formula (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (hp : L ≤ ‖p‖) : fourthStage a L η t p = standard a L t p :=
  fourth_outer ha hL he t (by linarith [he.2])

theorem inner_outer (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ)
    (hp : ‖p‖ ≤ L) (hp' : L < ‖p'‖) :
    fourthStage a L η t p ≠ fourthStage a L η t p' := by
  rw [outer_formula ha hL he t hp'.le,standard]
  intro eq
  rcases inner_alternative ha hL he t hp with ⟨hs,ht⟩|⟨y,hy,_,h⟩
  · rw [eq,rim_end ht] at hs
    have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hs
    rw [flat_norm ha] at hb
    nlinarith [sq_nonneg ‖p'‖]
  · have hi : y.1 = p' := congrArg Prod.fst (flatChart_injective ha (h.symm.trans eq))
    exact hp'.not_ge (hi ▸ hy)

theorem entire_injective (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ) :
    Function.Injective (fourthStage a L η t) := by
  intro p p' h
  rcases le_or_gt ‖p‖ L with H|H <;> rcases le_or_gt ‖p'‖ L with H'|H'
  · exact stage_inj ha hL he t (mem_closedBall_zero_iff.mpr H)
      (mem_closedBall_zero_iff.mpr H') h
  · exact (inner_outer ha hL he t H H' h).elim
  · exact (inner_outer ha hL he t H' H h.symm).elim
  rw [outer_formula ha hL he t H.le,outer_formula ha hL he t H'.le] at h
  exact congrArg Prod.fst (flatChart_injective ha h)

theorem standard_smooth (ha : signOK a) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => standard a L z.1 z.2) := by
  have hf := MarkedFrame.chart_slice_smooth ha L 0
  change ContDiff ℝ ∞ (ray a L 0) at hf
  rw [show ray a L 0 = flatChart a from funext (flat_ray ha L)] at hf
  have hA : ContDiff ℝ ∞ (fun z : ℝ × Plane => bypassTime z.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)
  exact hf.comp (contDiff_snd.prodMk (contDiff_const.mul ((contDiff_const.mul hA).sub
    contDiff_const)))

theorem entire_smooth (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fourthStage a L η z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,p⟩
  rcases le_or_gt ‖p‖ L with hp|hp
  · exact time_smooth hL he ha t hp
  apply (standard_smooth ha L).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.norm.continuousAt (x:=(t,p))).eventually
    (lt_mem_nhds hp)] with z hz
  exact outer_formula ha hL he z.1 hz.le

theorem standard_rank (_ha : signOK a) (L t : ℝ) (p : Plane) :
    Function.Injective (fderiv ℝ (standard a L t) p) := by
  let f := (MarkedFrame.straight a 0).toContinuousLinearMap
  have h : HasFDerivAt (standard a L t) f p :=
    (f.hasFDerivAt.const_add (rimQ L t • MarkedFrame.ν a 0))
  rw [h.fderiv]
  exact (MarkedFrame.straight a 0).injective

theorem entire_rank (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ) (p : Plane) :
    Function.Injective (fderiv ℝ (fourthStage a L η t) p) := by
  rcases le_or_gt ‖p‖ L with hp|hp
  · exact fourth_rank ha hL he t hp
  have hk : fourthStage a L η t =ᶠ[𝓝 p] standard a L t := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact outer_formula ha hL he t hx.le
  rw [hk.fderiv_eq]
  exact standard_rank ha L t p

/-- Before extraction any retained triple is zero. After the bypass the
unchanged fourth plane is at distance 20L. -/
theorem untouched (D : Family L) (ha : signOK a) (he : widthOK L η)
    (t : ℝ) (hi : ∀ i, FourDisk.coords (fourthStage a L η t p) ∈
      range (D.patch (rise L t) (turn t) i)) : ‖p‖ ≤ L := by
  have hL := D.positive
  by_contra! hp
  rw [outer_formula ha hL he t hp.le,standard] at hi
  have ht := clock_active hL t
  have h := flat_norm ha p (rimQ L t)
  rcases le_or_gt t 0 with h0|h0
  · have hz := FourDisk.at_zero D _ ht
      (by simp [rise,Real.smoothTransition.zero_of_nonpos h0]) hi
    rw [hz,norm_zero] at h
    nlinarith [sq_nonneg (rimQ L t)]
  have hb := (FourDisk.box D ht hi).2
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  have hR := rim_end (L:=L) (t:=t) (Real.smoothTransition.one_of_one_le (by linarith))
  rw [h,hR] at hh
  nlinarith only [hh,sq_nonneg ‖p‖,sq_pos_of_pos hL]

def complete (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ) :=
  (MarkedRound.family hL (fine he)).union (rise L t) (turn t)
    (FourDisk.coords ∘ fourthStage a L η t)

def extendSource (L : ℝ) : Source (FourDisk.Patch L) → Source Plane :=
  Sum.map id Subtype.val

theorem extendSource_inj (L : ℝ) : Function.Injective (extendSource L) :=
  Function.Injective.sumMap Function.injective_id Subtype.val_injective

theorem restrict_source (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ) :
    complete hL he a t ∘ extendSource L = deformation hL he a t := by
  funext x
  rcases x with ⟨i,p⟩|p <;> rfl

theorem no_four (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (pts : Fin 4 → Source Plane)
    (hd : Function.Injective pts) (X : FixedFoot.Point) :
    ¬ ∀ i, complete hL he a t (pts i) = X := by
  intro h
  let D := MarkedRound.family hL (fine he)
  have hg := FourDisk.coords_injective.comp (entire_injective ha hL he t)
  have hi := (FourDisk.four_imp D (clock_active hL t) hg pts hd X h).2
  have covered (x : Source Plane) (hx : complete hL he a t x = X) :
      ∃ y, extendSource L y = x := by
    rcases x with ⟨i,p⟩|p
    · exact ⟨.inl (i,p),rfl⟩
    rw [← hx] at hi
    exact ⟨.inr ⟨p,mem_closedBall_zero_iff.mpr (untouched D ha he t hi)⟩,rfl⟩
  choose v hv using fun i => covered (pts i) (h i)
  apply no_quadruple hL he ha t v _ X
  · intro i
    rw [← restrict_source,Function.comp_apply,hv,h]
  · intro i j hij
    apply hd
    rw [← hv i,← hv j,hij]

theorem small_near_pole {X : FixedFoot.Point} (hL : 0 < L)
    (h : normSq (X - pole L) ≤ (L/3)^2) : normSq X < (20*L)^2 := by
  rcases X with ⟨x,y,z⟩
  simp only [normSq,pole,Prod.fst_sub,Prod.snd_sub] at *
  linarith [sq_nonneg (x-2*L),sq_nonneg (y-2*L),sq_nonneg (z-2*L),sq_pos_of_pos hL]

theorem terminal_source (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    (x : Source Plane) (hx : normSq (complete hL he a t x) < (20*L)^2) :
    ∃ y, extendSource L y = x := by
  rcases x with ⟨i,p⟩|p
  · exact ⟨.inl (i,p),rfl⟩
  rcases le_or_gt ‖p‖ L with hp|hp
  · exact ⟨.inr ⟨p,mem_closedBall_zero_iff.mpr hp⟩,rfl⟩
  exfalso
  change normSq (FourDisk.coords (fourthStage a L η t p)) < (20*L)^2 at hx
  rw [FourDisk.sq_formula,outer_formula ha hL he t hp.le,standard,flat_norm ha,
    rim_end (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 2))] at hx
  linarith [sq_nonneg ‖p‖]

theorem terminal_triples (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t)
    {X : FixedFoot.Point} (hx : normSq X < (20*L)^2) :
    MarkedRound.ThreeAt (complete hL he a t) X ↔
    MarkedRound.ThreeAt (deformation hL he a t) X := by
  rw [← restrict_source hL he a t]
  constructor
  · rintro ⟨u,hu,huX⟩
    choose v hv using fun i => terminal_source ha hL he ht (u i) (by rw [huX]; exact hx)
    refine ⟨v, ?_, fun i => ?_⟩
    · intro i j hij
      apply hu
      rw [← hv i,← hv j,hij]
    · rw [Function.comp_apply,hv,huX]
  · rintro ⟨u,hu,huX⟩
    exact ⟨extendSource L ∘ u,(extendSource_inj L).comp hu,huX⟩

theorem eight (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | normSq (X - pole L) ≤ (L/3)^2 ∧
      MarkedRound.ThreeAt (complete hL he a t) X}.ncard = 8 := by
  rw [← endpoint_eight ha hL he ht]
  congr 1
  ext X
  exact and_congr_right fun hx => terminal_triples ha hL he ht (small_near_pole hL hx)

theorem eight_open (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (ht : 2 ≤ t) :
    {X | normSq (X - pole L) < (L/3)^2 ∧
      MarkedRound.ThreeAt (complete hL he a t) X}.ncard = 8 := by
  rw [← endpoint_eight_open ha hL he ht]
  congr 1
  ext X
  exact and_congr_right fun hx => terminal_triples ha hL he ht (small_near_pole hL hx.le)

/-- Points with a moved fourth preimage are confined to the isolated
chart, before and after the replacement. -/
theorem fourth_support (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (p : Plane) (h : fourthStage a L η t p ≠ standard a L t p) :
    ‖p‖ < L ∧ ‖fourthStage a L η t p‖ ≤ 21*L ∧ ‖standard a L t p‖ ≤ 21*L := by
  have hp : ‖p‖ < L := lt_of_not_ge (fun e => h (outer_formula ha hL he t e))
  refine ⟨hp,inner_bound ha hL he t hp.le,?_⟩
  have hr : rimQ L t ∈ Icc (-(20*L)) (20*L) := by
    have H : bypassTime t ∈ Icc (0 : ℝ) 1 := unit_step _
    unfold rimQ
    constructor <;> nlinarith only [H.1,H.2,hL]
  apply le_of_sq_le_sq _ (by positivity)
  rw [standard,flat_norm ha]
  nlinarith only [sq_le_sq' hr.1 hr.2,(sq_le_sq₀ (norm_nonneg p) hL.le).mpr hp.le,
    sq_nonneg L]

end ChartMovie
end
#print axioms ChartMovie.no_four
#print axioms ChartMovie.eight
#print axioms ChartMovie.eight_open
#print axioms ChartMovie.entire_smooth
#print axioms ChartMovie.entire_rank
#print axioms ChartMovie.entire_injective
#print axioms ChartMovie.fourth_support
