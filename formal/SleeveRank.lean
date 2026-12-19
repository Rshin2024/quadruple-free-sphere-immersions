import SleeveData

/-!
# The three spatial columns on the central axis
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

theorem slice_smooth {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E → G}
    (h : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  h.comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id)

theorem slice_diff {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G → Y}
    (h : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (fun z : E × G => fderiv ℝ (f z.1) z.2) := by
  let j := ContinuousLinearMap.inr ℝ E G
  have he (z : E × G) : fderiv ℝ (f z.1) z.2 = (fderiv ℝ (uncurry f) z).comp j := by
    have hj : HasFDerivAt (fun v => (z.1,v)) j z.2 :=
      (hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (((h.differentiable (by simp) z).hasFDerivAt).comp z.2 hj).fderiv
  simp_rw [he]
  exact (h.fderiv_right (by simp)).clm_comp contDiff_const

theorem velocity_smooth (h : ContDiff ℝ ∞ (uncurry A)) :
    ContDiff ℝ ∞ (uncurry (velocity A)) := by
  have hh : uncurry (velocity A) = fun z : ℝ × ℝ => fderiv ℝ (A z.1) z.2 1 :=
    funext fun _ => fderiv_apply_one_eq_deriv.symm
  rw [hh]
  exact (slice_diff h).clm_apply contDiff_const

theorem columns_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → Y} {M : E → Frame} (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) :
    ContDiff ℝ ∞ (fun z => columns (v z) (M z)) := by
  let i := ContinuousLinearMap.fst ℝ ℝ P
  let j := ContinuousLinearMap.snd ℝ ℝ P
  have he (z : E) : columns (v z) (M z) = i.smulRight (v z) + (M z).comp j := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  simp_rw [he]
  exact (contDiff_const.smulRight hv).add (hM.clm_comp contDiff_const)

theorem plane_smooth (h : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (plane B) :=
  ContDiff.fderiv (f:=fun q p => B (q,p)) h contDiff_const (by simp)

theorem plane_at (h : ContDiff ℝ ∞ B) (q : ℝ) (p : P) :
    plane B q p = fderiv ℝ B (q,0) (0,p) := by
  have hj : HasFDerivAt (fun p => (q,p)) (ContinuousLinearMap.inr ℝ ℝ P) 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) q 0).prodMk (hasFDerivAt_id 0)
  exact DFunLike.congr_fun (((h.differentiable (by simp) (q,0)).hasFDerivAt.comp 0 hj).fderiv) p

theorem axis_column (hB : ContDiff ℝ ∞ B) (hA : ContDiff ℝ ∞ (uncurry A))
    (he : ∀ q ∈ I, B (q,0) = A t q) (hq : q ∈ I) :
    fderiv ℝ B (q,0) (1,0) = velocity A t q := by
  let j := ContinuousLinearMap.inl ℝ ℝ P
  have h := ((hB.differentiable (by simp) (q,0)).hasFDerivAt.comp q
    (f:=⇑j) j.hasFDerivAt)
  have hh : EqOn (B ∘ j) (A t) I := fun r hr => he r hr
  have hd := (slice_smooth hA t).differentiable (by simp) q
  have hE := (uniqueDiffOn_Icc zero_lt_one q hq).eq
    h.hasFDerivWithinAt (hd.hasFDerivAt.hasFDerivWithinAt.congr hh (he _ hq))
  exact (DFunLike.congr_fun hE (1:ℝ)).trans fderiv_apply_one_eq_deriv

theorem axis_derivative (hB : ContDiff ℝ ∞ B) (hA : ContDiff ℝ ∞ (uncurry A))
    (he : ∀ q ∈ I, B (q,0) = A t q) (hq : q ∈ I) :
    fderiv ℝ B (q,0) = columns (velocity A t q) (plane B q) := by
  apply ContinuousLinearMap.ext
  rintro ⟨r,p⟩
  rw [columns_apply,plane_at hB,← axis_column hB hA he hq,← map_smul,← map_add]
  simp

theorem foot_plane (he : End A H room d b c t B) (hc : 0 < c) :
    plane B 1 = fderiv ℝ (H t) 0 := by
  have h : (fun p => B (1,p)) =ᶠ[𝓝 0] H t := by
    filter_upwards [ball_mem_nhds (0:P) hc] with p hp
    exact he.foot _ (mem_ball_zero_iff.mp hp).le
  exact h.fderiv_eq

def capFrame (A : Axis) (H : Foot) (t : ℝ) : Full :=
  columns (velocity A t 1) (fderiv ℝ (H t) 0)

theorem end_frame (hA : ContDiff ℝ ∞ (uncurry A)) (hc : 0 < c)
    (h : End A H room d b c t B) : fderiv ℝ B (1,0) = capFrame A H t := by
  rw [axis_derivative h.smooth hA h.axis one_mem,foot_plane h hc,capFrame]

theorem cap_smooth (hA : ContDiff ℝ ∞ (uncurry A)) (hH : ContDiff ℝ ∞ (uncurry H)) :
    ContDiff ℝ ∞ (capFrame A H) :=
  columns_smooth ((velocity_smooth hA).comp (f:=fun t => (t,1))
    (contDiff_id.prodMk contDiff_const)) (hH.fderiv contDiff_const (by simp))

theorem full_invertible {E : Full} (h : Injective E) : E.IsInvertible := by
  have hd : Module.finrank ℝ Section = Module.finrank ℝ Y := by
    simp [Section,P,Y,Module.finrank_prod]
  have hs : Surjective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=E.toLinearMap)).mp h
  exact ⟨(LinearEquiv.ofBijective E.toLinearMap ⟨h,hs⟩).toContinuousLinearEquiv,rfl⟩

end SphereQ.Sleeves
end
