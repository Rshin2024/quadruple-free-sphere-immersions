import LoopData
import EversionLowerDegree
import GP

/-! # The ordered four-point incidence space of a regular square -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

abbrev Points := Fin 4 → V
abbrev E := ℝ × ℝ × Points × Y
abbrev Z := Fin 4 → ℝ × Y
abbrev Height := Params → V → ℝ
abbrev Sheet := Params → Map

def region : Set E := {z | (∀ i, z.2.2.1 i ≠ 0) ∧ Injective z.2.2.1}
def residual (H : Sheet) (z : E) : Z :=
  fun i => (‖z.2.2.1 i‖^2 - 1, H (z.1,z.2.1) (radial (z.2.2.1 i)) - z.2.2.2)
def values (h : Height) (z : E) (i : Fin 4) : ℝ := h (z.1,z.2.1) (z.2.2.1 i)
def gap (h : Height) (i : Fin 3) (z : E) : ℝ := values h z i.succ - values h z i.castSucc

structure Generic (H : Sheet) (h : Height) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry h)
  ends : ∀ z ∈ region, (z.1 = 0 ∨ z.1 = 1) → z.2.1 ∈ Icc (0:ℝ) 1 →
    residual H z = 0 → Injective (values h z)
  one : ∀ z ∈ region, z.1 ∈ Ioo (0:ℝ) 1 → z.2.1 ∈ Ioo (0:ℝ) 1 →
    residual H z = 0 → ∀ i, gap h i z = 0 →
      Injective ((fderiv ℝ (residual H) z).prod (fderiv ℝ (gap h i) z))
  two : ∀ z ∈ region, z.1 ∈ Ioo (0:ℝ) 1 → z.2.1 ∈ Ioo (0:ℝ) 1 →
    residual H z = 0 → ∀ i j, gap h i z = 0 → gap h j z = 0 → i = j

def Perturbation : Prop :=
  ∀ {F G : Movie}, Regular F → Regular G → TransverseOn F 0 1 → TransverseOn G 0 1 →
    Free (F 0) → Free (F 1) → Equivalent F G → ∃ H h, Deformation F G H ∧ Generic H h

end SphereQ.Parity
end
