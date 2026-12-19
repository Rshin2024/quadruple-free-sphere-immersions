import FingerPointed
import ConvertCalibrationData

/-!
# Sign at the pole of the original finger

The axis runs from the marked triple towards the foot. The source
factor makes this test independent of the orientation of the chosen
disk chart. The value is true when the normal points towards the foot.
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

def Data.axisVector (K : Data u f) : Y := fderiv ℝ K.tube 0 (1,0)

def Data.bubbleBit (K : Data u f) : Bool := by
  classical
  exact decide (0 < pressure K.bubble K.foot 0 K.axisVector * polar K.foot 0)

theorem Data.bubbleBit_iff (K : Data u f) : K.bubbleBit = true ↔
    0 < pressure K.bubble K.foot 0 K.axisVector * polar K.foot 0 := by
  simp [Data.bubbleBit]

end SphereQ.Finger
end
