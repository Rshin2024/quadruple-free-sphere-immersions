import FingerOutcome

/-! # A ball containing the local moves -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff
namespace SphereQ.Finger

def smallBall (y : Y) (R : ℝ) := {X | normSq (X-y) < R^2}

theorem small_open (y : Y) (R : ℝ) : IsOpen (smallBall y R) :=
  isOpen_lt (ChartMovie.Pasting.ns_cont.comp (continuous_id.sub continuous_const))
    continuous_const

theorem in_small {R : ℝ} (hR : 0 < R) (y : Y) : y ∈ smallBall y R := by
  simpa [smallBall,normSq] using sq_pos_of_pos hR

end SphereQ.Finger
end
