import FingerOrientationVelocity
import FingerOrientationSide
import FingerOrientationPole

/-!
# The pole sign in the extracted placement

The target tilt is arbitrary subject to the two strict clock
inequalities. In particular its size and the choice of octant do
not enter the value of the fourth bit.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Attachments (Side pressure polar)
open SphereQ.Convert (eventBits splitFour split_last)
open Tubes (Section)
open Mount (e₁ e₂)
open TestSpheres (det orientation)

variable {u : U} {f : SphereQ.Map} {K : Data u f} {τ : GP.Tilt}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

theorem event_bubble_bit (h : Round K) (safe : GP.Safe K.move τ)
    (ho : Ordinary (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A)
    (M : EventModel (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A ε) :
    eventBits M 3 = K.bubbleBit := by
  rw [eventBits,comp_apply,M.order.last]
  apply pole_bit_of_side h safe (t:=GP.clock τ (1/2,K.tube 0))
  have hv : splitFour ε M.σ 3 * A (0,K.axisVector) 3 < 0 := by
    rw [split_last]
    exact fourth_axis_neg safe ho M
  exact negative_level_side (safe.regular K.move_regular) ho M 3 hv

theorem event_bubble_radial (h : Round K) (safe : GP.Safe K.move τ)
    (ho : Ordinary (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A)
    (M : EventModel (GP.tilted K.move τ) (GP.clock τ (1/2,K.tube 0)) (K.tube 0) K.four A ε) :
    0 < orientation (eventBits M 3) *
      pressure K.bubble K.foot 0 (K.bubble (K.foot 0) - K.tube 0) * polar K.foot 0 := by
  rw [event_bubble_bit h safe ho M]
  exact Data.radial_sign h

end SphereQ.Finger
end
#print axioms SphereQ.Finger.event_bubble_bit
#print axioms SphereQ.Finger.event_bubble_radial
