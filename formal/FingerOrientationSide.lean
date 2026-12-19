import FingerOrientationProjection
import ConvertCalibrationRay

/-!
# Reading the sign with any transverse vector

Expand the chosen vector in the ordered spatial frame of the event
sheet. The level derivative and the geometric normal both kill the
two tangent coordinates. The pressure and the signed level therefore
measure the same remaining component up to a fixed nonzero factor.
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

open Attachments (dot)
open SphereQ.Convert (rayFactor spatial_tangent eventBit splitFour)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}

theorem negative_level_side (hf : SphereQ.Regular F) (ho : Ordinary F t y p A)
    (M : EventModel F t y p A ε) (j : Fin 4) {v : Y}
    (hv : splitFour ε M.σ j * A (0,v) j < 0) :
    Side (F t) (param (p j)) 0 v (eventBit F t p A ε M.σ j) := by
  let T := fderiv ℝ (F t ∘ param (p j)) 0
  let n := eventNormal F t (p j)
  have hd : Injective T := Attachments.param_rank (hf.2 t) _ _
  have hpos : 0 < dot n n := WallSwitch.normal_pos hd
  have hi : Injective (Sleeves.columns n T) :=
    Attachments.rank_of_dot hd (WallSwitch.normal_perp T) hpos.ne'
  have hs : Surjective (Sleeves.columns n T) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(Sleeves.columns n T).toLinearMap) (by simp [Section,P,Y,Module.finrank_prod])).mp hi
  obtain ⟨⟨r,w⟩,hw⟩ := hs v
  have ht : A (0,T w) j = 0 := by
    have h := ho.normal j (0,w)
    rw [GP.based_tangent,spatial_tangent hf] at h
    exact h
  have h₁ : r * rayFactor M j < 0 := by
    have he : ((0:ℝ),v) = r • ((0:ℝ),n) + ((0:ℝ),T w) := Prod.ext (by simp) hw.symm
    rw [he,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ht,add_zero,
      mul_left_comm] at hv
    exact hv
  have h₂ : pressure (F t) (param (p j)) 0 v = r * dot n n := by
    change det v (T e₁) (T e₂) = _
    rw [← Attachments.dot_nvec,← hw,Attachments.dot_law]
    change r * dot n n + dot n (T w) = r * dot n n
    rw [show dot n (T w) = 0 from WallSwitch.normal_perp T w,add_zero]
  have hc : 0 < orientation (eventBit F t p A ε M.σ j) *
      (rayFactor M j * polar (param (p j)) 0) := Convert.oriented_calibration M hf ho j
  unfold Side
  rw [h₂]
  apply pos_of_mul_pos_left _ (sq_nonneg (rayFactor M j))
  linarith only [mul_pos (neg_pos.mpr h₁) (mul_pos hc hpos)]

theorem pole_bit_of_side (h : Round K) (safe : GP.Safe K.move τ)
    {t : ℝ} {b : Bool}
    (hs : Side (GP.tilted K.move τ t) (param (K.foot 0)) 0 K.axisVector b) :
    b = K.bubbleBit := by
  have hf := (safe.regular K.move_regular).2 t
  have he := (Attachments.side_param hf K.smooth_foot K.polar_ne).mpr hs
  unfold Side at he
  rw [Data.tilt_pressure h safe t] at he
  cases b <;> simp [Data.bubbleBit,orientation] at * <;> linarith

end SphereQ.Finger
end
#print axioms SphereQ.Finger.negative_level_side
