import ConvertCalibrationRay

/-!
# Stability of the measured side in physical space

The local level functions need only be smooth in a neighbourhood of
the event. Their inverse coverage can be used with arbitrarily small
source neighbourhoods. It therefore transfers the orientation test
to every nearby preimage in the corresponding patch.
-/
noncomputable section
open Set Filter Function ChartMovie
open ChartMovie.Crossing (World Levels Patch IsSign SameSide)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J)
open Attachments (polar pressure Side)
open TestSpheres (orientation)
open Mount (e₁ e₂)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
    {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

theorem approach_side (hf : Regular F) (x : S) (V : Y) (b : Bool)
    (hs : Side (F t) (param x) 0 V b) :
    ∀ᶠ z : Patch in 𝓝 0, Side (F (t+z.1)) (param x) z.2 V b := by
  have hd : Continuous (fun z : Patch =>
      fderiv ℝ (F (t+z.1) ∘ param x) z.2) :=
    (GP.spatial_derivative_cont (spatial_smooth hf.1 x)).comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hc : Continuous (fun z : Patch => pressure (F (t+z.1)) (param x) z.2 V) :=
    Attachments.continuous_det continuous_const (hd.clm_apply continuous_const)
      (hd.clm_apply continuous_const)
  have hp := (Attachments.polar_cont (param_smooth x)).comp (continuous_snd (X:=ℝ))
  have h : Continuous (fun z : Patch =>
      -orientation b * pressure (F (t+z.1)) (param x) z.2 V * polar (param x) z.2) :=
    (continuous_const.mul hc).mul hp
  apply (h.tendsto 0).eventually
  apply lt_mem_nhds
  simpa only [Side,Prod.fst_zero,Prod.snd_zero,add_zero] using hs

variable (M : EventModel F t y p A ε)

def eventLevel (j : J) (s : ℝ) (X : Y) :=
  splitFour ε M.σ j * M.G (s,X-y) j

theorem level_deriv (j : J) (w : World) (hw : ContDiffAt ℝ ∞ M.G w) :
    HasFDerivAt (eventLevel M j w.1)
      (splitFour ε M.σ j • (ContinuousLinearMap.proj j : Levels →L[ℝ] ℝ).comp
        ((fderiv ℝ M.G w).comp (ContinuousLinearMap.inr ℝ ℝ Y))) (y+w.2) := by
  have hd : HasFDerivAt (fun X : Y => (w.1,X-y)) (ContinuousLinearMap.inr ℝ ℝ Y) (y+w.2) :=
    (hasFDerivAt_const w.1 _).prodMk ((hasFDerivAt_id _).sub_const y)
  have hG : HasFDerivAt M.G (fderiv ℝ M.G w) (w.1,y+w.2-y) := by
    rw [add_sub_cancel_left,Prod.mk.eta]
    exact (hw.differentiableAt (by simp)).hasFDerivAt
  have hl := (hasFDerivAt_apply (𝕜:=ℝ) j (M.G (w.1,y+w.2-y))).comp (y+w.2)
    (hG.comp (y+w.2) (f:=fun X => (w.1,X-y)) hd)
  exact hl.const_smul (splitFour ε M.σ j)

theorem level_positive (hf : Regular F) (ho : Ordinary F t y p A) (j : J) :
    ∀ᶠ w : World in 𝓝 0, DifferentiableAt ℝ (eventLevel M j w.1) (y+w.2) ∧
      0 < fderiv ℝ (eventLevel M j w.1) (y+w.2) (eventRay M j) := by
  have hs : ContinuousAt (fun w : World =>
      splitFour ε M.σ j * (fderiv ℝ M.G w (0,eventRay M j)) j) 0 :=
    continuousAt_const.mul ((continuous_apply j).continuousAt.comp
      ((M.transverse.smooth.at_zero.continuousAt_fderiv (by simp)).clm_apply continuousAt_const))
  have h₀ : 0 < splitFour ε M.σ j * (fderiv ℝ M.G 0 (0,eventRay M j)) j := by
    rw [M.derivative]
    exact positive_ray M hf ho j
  filter_upwards [M.transverse.smooth,hs.tendsto.eventually (lt_mem_nhds h₀)] with w hw h
  have hd := level_deriv M j w hw
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  exact h

theorem lift_side (hf : Regular F) (ho : Ordinary F t y p A) (i : J) :
    ∀ᶠ w : World in 𝓝 0, ∀ x ∈ M.U i, based F t y w.1 x = w.2 →
      ∃ r, x = param (p (M.q i)) r ∧
        Side (F (t+w.1)) (param (p (M.q i))) r (-(eventRay M (M.q i))) (eventBits M i) := by
  let j := M.q i
  let X := p j
  let U := {z : Patch | param X z.2 ∈ M.U i ∧
    Side (F (t+z.1)) (param X) z.2 (-(eventRay M j)) (eventBits M i)}
  have hu : U ∈ 𝓝 0 := by
    have hx : Continuous (fun z : Patch => param X z.2) :=
      (param_smooth X).continuous.comp continuous_snd
    have hm : param X 0 ∈ M.U i := M.centre i
    exact ((hx.tendsto 0).eventually ((M.patches.open_sets i).eventually_mem hm)).and
      (approach_side hf X _ _ (negative_ray M hf ho j))
  filter_upwards [M.local_fibres,(M.defining j).cover U hu] with w hw hc x hx hx'
  have hz : M.G w j = 0 := (hw.2 i).iff.mpr ⟨x,hx,hx'⟩
  obtain ⟨z,hz',he⟩ := hc hz
  have ht : z.1 = w.1 := congrArg Prod.fst he
  have hv : based F t y w.1 (param X z.2) = w.2 := by
    rw [← ht]
    exact congrArg Prod.snd he
  refine ⟨z.2,(hw.2 i).unique x hx _ hz'.1 hx' hv,?_⟩
  rw [← ht]
  exact hz'.2

end SphereQ.Convert
end
#print axioms SphereQ.Convert.lift_side
#print axioms SphereQ.Convert.level_positive
