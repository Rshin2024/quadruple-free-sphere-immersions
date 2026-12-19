import ConvertSigns
import ConvertEvent

/-!
# Measuring the coorientation in the ordered source charts

The signed level is positive on the side from which the axis
approaches the foot. The velocity in the placement points towards
the foot. Accordingly a negative signed level on the positively
oriented normal gives the Boolean value true.
-/
noncomputable section
open Set Filter Function ChartMovie
open ChartMovie.Crossing (World Levels)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (polar)

def eventNormal (F : Movie) (t : ℝ) (x : S) : Y :=
  WallSwitch.nvec (fderiv ℝ (F t ∘ param x) 0)

def calibration (F : Movie) (t : ℝ) (p : Fin 4 → S) (A : World →L[ℝ] Levels)
    (ε : Fin 3 → ℝ) (σ : ℝ) (j : J) : ℝ :=
  splitFour ε σ j * A (0,eventNormal F t (p j)) j * polar (param (p j)) 0

def eventBit (F : Movie) (t : ℝ) (p : Fin 4 → S) (A : World →L[ℝ] Levels)
    (ε : Fin 3 → ℝ) (σ : ℝ) (j : J) : Bool := by
  classical
  exact decide (calibration F t p A ε σ j < 0)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} (M : EventModel F t y p A ε)

def eventBits : J → Bool := eventBit F t p A ε M.σ ∘ M.q

theorem eventBits_iff (i : J) : eventBits M i = true ↔ calibration F t p A ε M.σ (M.q i) < 0 := by
  simp [eventBits,eventBit]

end SphereQ.Convert
end
