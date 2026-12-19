import FingerOrientationData

/-!
# A positive time tilt and the direction of pole motion

The three old sheets have vertical material lines over the marked
value. Their conormal rows vanish on the positive time vector. Thus
the fourth row cannot vanish there. Its sign follows from the defining
function on the later side. The tilted fourth trajectory passes through
the value with strictly positive speeds in both time and axial station.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Attachments (Side pressure polar)
open SphereQ.Convert (eventBits calibration eventNormal)
open Tubes (Section)
open Mount (e₁ e₂)
open TestSpheres (det orientation)

variable {u : U} {f : SphereQ.Map} {K : Data u f} {τ : GP.Tilt}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}

/-- A row of the level derivative vanishes on any differentiable
reparametrization of the corresponding material trajectory. -/
theorem material_row (hf : SphereQ.Regular F) (ho : Ordinary F t y p A)
    (i : Fin 4) {θ : ℝ → ℝ} {a b : ℝ} {v : Y} (ht : t = θ a)
    (hs : HasDerivAt θ b a)
    (hv : HasDerivAt (fun r => F (θ r) (p i)) v a) :
    A (b,v) i = 0 := by
  have hp : HasDerivAt (fun r => (θ r,(0:P))) (b,0) a :=
    hs.prodMk (hasDerivAt_const _ _)
  have hh := ((GP.trace_smooth hf.1 (p i)).differentiable (by simp) (t,0)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq a hp (Prod.ext ht rfl)
  have he : GP.traceIn F (p i) ∘ (fun r => (θ r,(0:P))) =
      (fun r => (θ r,F (θ r) (p i))) := by
    funext r; simp [GP.traceIn]
  rw [he] at hh
  rw [← hh.unique (hs.prodMk hv)]
  have h := ho.normal i (b,0)
  rw [GP.based_tangent] at h
  exact h

theorem vertical_ne (hf : SphereQ.Regular F) (ho : Ordinary F t (K.tube 0) K.four A)
    (hfix : ∀ s z, z ∉ K.support → F s z = f z) :
    A (1,0) 3 ≠ 0 := by
  intro hz
  have hv (i : Fin 3) : A (1,0) i.castSucc = 0 := by
    apply material_row hf ho i.castSucc rfl (hasDerivAt_id' t)
    have he : (fun s => F s (K.four i.castSucc)) = (fun _ => K.tube 0) := by
      funext s
      rw [K.first_three,hfix s _ (K.retained i),K.mark.value]
    rw [he]
    exact hasDerivAt_const _ _
  have he : A (1,0) = 0 := by
    funext j
    exact Fin.lastCases hz hv j
  have hh : ((1:ℝ),(0:Y)) = 0 := ho.independent (he.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hh)

theorem fourth_time_pos (hf : SphereQ.Regular F) (ho : Ordinary F t (K.tube 0) K.four A)
    (M : EventModel F t (K.tube 0) K.four A ε)
    (hfix : ∀ s z, z ∉ K.support → F s z = f z) :
    0 < M.σ * A (1,0) 3 := by
  have hA := (M.transverse.smooth.at_zero.differentiableAt (by simp)).hasFDerivAt
  rw [M.derivative] at hA
  have hd := (hasFDerivAt_apply (𝕜:=ℝ) 3 (M.G 0)).comp 0 hA
  have hv : HasDerivAt (fun s : ℝ => (s,(0:Y))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  let g := fun s => M.σ * M.G (s,0) 3
  have hg : HasDerivAt g (M.σ * A (1,0) 3) 0 :=
    (hd.comp_hasDerivAt_of_eq 0 hv rfl).const_mul _
  have hz : g 0 = 0 := by
    change M.σ * M.G 0 3 = 0
    rw [M.transverse.zero,Pi.zero_apply,mul_zero]
  apply lt_of_le_of_ne _ (mul_ne_zero M.fourth_sign.ne (vertical_ne hf ho hfix)).symm
  apply ge_of_tendsto (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds M.fourth_later,
    eventually_nhdsWithin_of_eventually_nhds (centered M hfix)] with s hs hm hc
  have hp : 0 < g s := by
    unfold g; rw [← hc];exact hm hs
  rw [slope_def_field,hz,sub_zero,sub_zero]
  exact (div_pos hp hs).le

theorem Data.pole_velocity (K : Data u f) :
    HasDerivAt (fun r => K.move r (K.foot 0)) (K.toShape.h • K.axisVector) (1/2) := by
  have he : (fun r => K.move r (K.foot 0)) = K.tube ∘
      (fun r => (K.toShape.pole r,(0:P))) := by
    funext r
    rw [Data.move,Data.play,K.on_foot _ _ K.zero_mem,K.toShape.cross_zero]
    rfl
  have hp := K.toShape.pole_speed.prodMk (hasDerivAt_const _ (0:P))
  have hh := ((K.smooth.differentiable (by simp) 0).hasFDerivAt).comp_hasDerivAt_of_eq
    (1/2) hp (by rw [(K.toShape.pole_zero_iff _).mpr rfl];rfl)
  rw [he,Data.axisVector,← map_smul]
  simpa using hh

theorem fourth_axis_neg (safe : GP.Safe K.move τ)
    (ho : Ordinary (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A)
    (M : EventModel (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A ε) :
    M.σ * A (0,K.axisVector) 3 < 0 := by
  have hf := safe.regular K.move_regular
  have ht := fourth_time_pos hf ho M (fun _ z hz => K.outside _ _ (K.omits hz))
  let θ := GP.track K.move τ (K.four 3)
  have hs : ContDiff ℝ ∞ θ := (GP.clock_smooth τ).comp
    (contDiff_id.prodMk (GP.trajectory_smooth K.move_regular.1 (K.four 3)))
  have h₀ : GP.clock τ (1/2,K.tube 0) = θ (1/2) := by
    unfold θ GP.track
    rw [K.move_crossing.value]
  have hv : HasDerivAt (fun s => GP.tilted K.move τ (θ s) (K.four 3))
      (K.toShape.h • K.axisVector) (1/2) := by
    simp only [GP.tilted,θ,safe.left]
    exact K.pole_velocity
  have hz := material_row hf ho 3 h₀ ((hs.differentiable (by simp) _).hasDerivAt) hv
  let r := deriv θ (1/2)
  have hr : 0 < r := safe.source _ _
  have he : (r,K.toShape.h • K.axisVector) =
      r • ((1:ℝ),(0:Y)) + K.toShape.h • ((0:ℝ),K.axisVector) := by simp
  change A (r,K.toShape.h • K.axisVector) 3 = 0 at hz
  rw [he,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul] at hz
  apply neg_of_mul_neg_right _ K.toShape.hpos.le
  linarith only [congrArg (fun x => M.σ * x) hz,mul_pos hr ht]

end SphereQ.Finger
end
#print axioms SphereQ.Finger.fourth_axis_neg
