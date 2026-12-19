import RelativeTriples

/-!
# The signed crossing of the fourth disk on the diagonal

The normal computed in the fourth parameter plane pairs positively
with the transported axis, because that frame is a proper rotation.
In particular the pairing with the direction of increasing diagonal
coordinate is exactly √3.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK complete coordMap)
open scoped ContDiff Topology RealInnerProductSpace
namespace SphereQ.Relative.Model

variable {L η t : ℝ} {a : Fin 3 → ℝ} {q : Plane}

theorem bubble_outer (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hq : L ≤ ‖q‖) : bubble a L η q = flat a (20*L) q := by
  rw [← finish_last ha hL he]
  change coordMap (ChartMovie.fourthStage a L η 2 q) = _
  rw [ChartMovie.outer_formula ha hL he 2 hq,ChartMovie.standard,
    ChartMovie.rim_end (Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2+2))]
  rfl

theorem bubble_center (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    bubble a L η 0 = pole (crossing L) := by
  rw [bubble,(fourth_pole ha hL he).1]
  rfl

theorem bubble_diagonal (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (ht : t ∈ Icc 0 L) :
    bubble a L η q = pole t ↔ q = 0 ∧ t = crossing L := by
  constructor
  · intro h
    have hq : ‖q‖ ≤ L := by
      by_contra! hu
      have hn := diagonal_upper hL ht
      rw [← h,bubble_outer ha hL he hu.le,flat_sq ha] at hn
      linarith [sq_nonneg ‖q‖,sq_pos_of_pos hL]
    have hF : MarkedRound.Normal a L (MarkedFrame.frame a L 1) :=
      MarkedFrame.frame_normal ha L 1
    have hs := (diagonal_hit ha hL he hF ht).mp
      (.inl ⟨⟨q,mem_closedBall_zero_iff.mpr hq⟩,h⟩)
    exact ⟨(bubble_regular ha hL he).2.1
      (h.trans (hs.symm ▸ (bubble_center ha hL he).symm)),hs⟩
  rintro ⟨rfl,rfl⟩
  exact bubble_center ha hL he

private theorem rotated_volume (A : MarkedBendBridge.E ≃ₗᵢ[ℝ] MarkedBendBridge.E) :
    pairing (MarkedLabels.cross
      (coordMap (A (MarkedFrame.inclusion (basis 0))))
      (coordMap (A (MarkedFrame.inclusion (basis 1))))) (coordMap (A MarkedFrame.pole)) =
      MarkedFrame.det A := by
  let E := PiLp.basisFun 2 ℝ (Fin 3)
  have he (i j : Fin 3) :
      LinearMap.toMatrix E E A.toLinearEquiv.toLinearMap i j =
        A (EuclideanSpace.single j 1) i := by
    rw [LinearMap.toMatrix_apply,PiLp.basisFun_repr,PiLp.basisFun_apply]
    rfl
  have h₀ : MarkedFrame.inclusion (basis 0) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> rfl
  have h₁ : MarkedFrame.inclusion (basis 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> rfl
  rw [h₀,h₁,MarkedFrame.det,← LinearMap.det_toMatrix E,Matrix.det_fin_three]
  simp only [he,MarkedFrame.pole]
  change pairing (MarkedLabels.cross (FourDisk.coords _) (FourDisk.coords _)) (FourDisk.coords _) = _
  simp only [pairing,MarkedLabels.cross,FourDisk.coords]
  ring

theorem frame_volume (ha : signOK a) (r : ℝ) :
    pairing (MarkedLabels.cross
      (coordMap (MarkedFrame.straight a r (basis 0)))
      (coordMap (MarkedFrame.straight a r (basis 1)))) (coordMap (MarkedFrame.ν a r)) = 1 := by
  have h := rotated_volume (MarkedFrame.rotate MarkedFrame.pole (MarkedFrame.ν a r))
  rw [MarkedFrame.rotate_axis (MarkedFrame.pole_unit.trans (MarkedFrame.unit ha r).symm),
    MarkedFrame.rotate_det MarkedFrame.pole_ne (MarkedFrame.pole_add_ne ha _)] at h
  exact h

theorem bubble_deriv (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (v : Plane) :
    fderiv ℝ (bubble a L η) 0 v = coordMap (MarkedFrame.straight a 1 v) := by
  have hg : DifferentiableAt ℝ (finalFourth a L η) 0 := by
    have h := ChartMovie.entire_smooth ha hL he
    have ht := h.comp (f := fun p : Plane => ((2:ℝ),p)) (contDiff_const.prodMk contDiff_id)
    change ContDiff ℝ ∞ (ChartMovie.fourthStage a L η 2) at ht
    rw [ChartMovie.fourth_after ha L η (by norm_num : (1:ℝ) ≤ 2)] at ht
    exact ht.differentiable (by simp) _
  change fderiv ℝ (coordMap ∘ finalFourth a L η) 0 v = _
  rw [fderiv_comp _ coordMap.differentiableAt hg,coordMap.fderiv,
    ContinuousLinearMap.comp_apply,(fourth_pole ha hL he).2.2 v]

theorem diagonal_axis (a : Fin 3 → ℝ) :
    (Real.sqrt 3) • coordMap (MarkedFrame.ν a 1) = pole 1 := by
  have hs : coordMap (MarkedFrame.ν a 1) =
      (1/Real.sqrt 3,1/Real.sqrt 3,1/Real.sqrt 3) :=
    Prod.ext (MarkedBendBridge.dir_end a 0)
      (Prod.ext (MarkedBendBridge.dir_end a 1) (MarkedBendBridge.dir_end a 2))
  rw [hs]
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  simp [pole,hr]

theorem bubble_pairing (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    pairing (normal4 (bubble a L η) 0) (pole 1) = Real.sqrt 3 := by
  rw [normal4,bubble_deriv ha hL he,bubble_deriv ha hL he,← diagonal_axis a,
    pairing_smul,frame_volume ha,mul_one]

theorem bubble_sheet (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    Embedded (sphereBall (60*L)) (footprint (60*L) (20*L)) (closedFootprint (60*L) (20*L))
      (bubble a L η) := by
  have hh := ChartMovie.local_comparison hL he ha
  have ht : (1:ℝ) ∈ time := ⟨zero_le_one,le_rfl⟩
  have h := (prescribed ha hL hh).fourth.at_time ht
  rw [disc_slice,closed_slice _ _ ht,height_one,added_finish hh] at h
  refine ⟨h,?_,(bubble_regular ha hL he).2.1.injOn,fun p _ => (bubble_regular ha hL he).2.2 p⟩
  rw [footprint_ball]
  exact (convex_ball _ _).isPreconnected

end SphereQ.Relative.Model
end
