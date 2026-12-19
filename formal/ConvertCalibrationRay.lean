import ConvertCalibrationData

/-!
# Choosing a ray on the positive side of an event sheet

The spatial normal crosses the sheet since the trace conormal is
nonzero, kills both spatial tangents, and kills a trace vector with
nonzero time component. Multiplying the normal by its signed level
derivative chooses the ray on the approach side of the foot.
-/
noncomputable section
open Set Filter Function ChartMovie
open ChartMovie.Crossing (World Levels Patch IsSign)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Section)
open Attachments (polar pressure Side dot)
open TestSpheres (orientation)
open Mount (e₁ e₂)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
    {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

theorem spatial_tangent (hf : Regular F) (x : S) (v : P) :
    GP.tangent F t x (0,v) = (0,fderiv ℝ (F t ∘ param x) 0 v) := by
  have hd := ((GP.trace_smooth hf.1 x).differentiable (by simp) (t,0)).hasFDerivAt.snd
  have he : HasFDerivAt (Prod.mk t : P → Patch) (ContinuousLinearMap.inr ℝ ℝ P) 0 :=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  have hh : fderiv ℝ (F t ∘ param x) 0 = _ := (hd.comp 0 he).fderiv
  exact Prod.ext (GP.trace_time hf.1 x _ _) (DFunLike.congr_fun hh v).symm

theorem conormal_ne (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    A (0,eventNormal F t (p j)) j ≠ 0 := by
  let x := p j
  let D := fderiv ℝ (F t ∘ param x) 0
  let n := eventNormal F t x
  have hd : Injective D := Attachments.param_rank (hf.2 t) _ _
  have hi : Injective (Sleeves.columns n D) :=
    Attachments.rank_of_dot hd (WallSwitch.normal_perp D) (WallSwitch.normal_pos hd).ne'
  have hs : Surjective (Sleeves.columns n D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(Sleeves.columns n D).toLinearMap) (by simp [Section,P,Y,Module.finrank_prod])).mp hi
  have ht (v : Patch) : A (GP.tangent F t x v) j = 0 := by
    rw [← GP.based_tangent _ _ _ y]
    exact ho.normal j v
  have hv (v : P) : A (0,D v) j = 0 := by
    rw [show ((0:ℝ),D v) = _ from (spatial_tangent (t:=t) hf x v).symm]
    exact ht _
  have ha : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=A.toLinearMap) Crossing.rank_world).mp ho.independent
  obtain ⟨w,hw⟩ := ha (Pi.single j 1)
  let u := GP.tangent F t x (w.1,0)
  obtain ⟨⟨r,v⟩,hz⟩ := hs (w.2-u.2)
  have he : w = u + r • ((0:ℝ),n) + ((0:ℝ),D v) := by
    change r • n + D v = w.2-u.2 at hz
    have he₁ : u.1 = w.1 := GP.trace_time hf.1 _ _ _
    apply Prod.ext
    · simp [he₁]
    · change w.2 = u.2 + r • n + D v
      rw [add_assoc,hz,add_sub_cancel]
  intro h
  have h' : A (0,n) j = 0 := h
  have hu : A u j = 0 := ht _
  have hh : A w j = 1 := by rw [hw,Pi.single_eq_same]
  rw [he,map_add,map_add,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,hu,h',hv,
    smul_zero,add_zero,add_zero] at hh
  exact zero_ne_one hh

variable (M : EventModel F t y p A ε)

theorem weight_sign (j : J) : IsSign (splitFour ε M.σ j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change IsSign (splitFour ε M.σ 3)
    rw [split_last]
    exact M.fourth_sign
  · rw [split_first]
    exact M.octant _

def rayFactor (j : J) : ℝ :=
  splitFour ε M.σ j * A (0,eventNormal F t (p j)) j

def eventRay (j : J) := rayFactor M j • eventNormal F t (p j)

theorem factor_ne (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    rayFactor M j ≠ 0 :=
  mul_ne_zero (weight_sign M j).ne (conormal_ne hf ho j)

theorem calibration_ne (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    calibration F t p A ε M.σ j ≠ 0 :=
  mul_ne_zero (factor_ne M hf ho j) (Attachments.polar_ne (param_smooth _)
    (Attachments.param_rank outward_regular _ _))

theorem positive_ray (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    0 < splitFour ε M.σ j * A (0,eventRay M j) j := by
  have he : ((0:ℝ),eventRay M j) = rayFactor M j • ((0:ℝ),eventNormal F t (p j)) :=
    Prod.ext (smul_zero _).symm rfl
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact mul_self_pos.mpr (factor_ne M hf ho j)

theorem oriented_calibration (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    0 < orientation (eventBit F t p A ε M.σ j) * calibration F t p A ε M.σ j := by
  have hn := calibration_ne M hf ho j
  by_cases h : calibration F t p A ε M.σ j < 0
  · simp [eventBit,h,orientation]
  · simpa [eventBit,h,orientation] using (lt_of_le_of_ne (le_of_not_gt h) hn.symm)

theorem negative_ray (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    Side (F t) (param (p j)) 0 (-(eventRay M j)) (eventBit F t p A ε M.σ j) := by
  let D := fderiv ℝ (F t ∘ param (p j)) 0
  let n := eventNormal F t (p j)
  have hh : 0 < dot n n := WallSwitch.normal_pos (Attachments.param_rank (hf.2 t) _ _)
  have he : pressure (F t) (param (p j)) 0 (-(eventRay M j)) =
      -rayFactor M j * dot n n := by
    change TestSpheres.det (-(rayFactor M j • n)) (D e₁) (D e₂) = _
    rw [← Attachments.dot_nvec]
    change dot n (-(rayFactor M j • n)) = _
    simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  unfold Side
  rw [he]
  have hc : 0 < orientation (eventBit F t p A ε M.σ j) *
      (rayFactor M j * polar (param (p j)) 0) := oriented_calibration M hf ho j
  linarith only [mul_pos hc hh]

end SphereQ.Convert
end
#print axioms SphereQ.Convert.calibration_ne
#print axioms SphereQ.Convert.negative_ray
