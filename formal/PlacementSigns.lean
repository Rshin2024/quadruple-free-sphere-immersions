import Placement
import MountFrame

/-!
# Physical signs of the four axes

The first vector in the physical determinant points from the insertion
towards the old sheet. Thus it gives a negative determinant for an
outward finger in a positive source chart. Multiplying by the radial
determinant of the chosen source disk makes the test independent of
the orientation of that chart.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open TestSpheres (det orientation)
open Mount (e₁ e₂)

def polar (a : P → S) (p : P) :=
  let A := fderiv ℝ (outward ∘ a) p
  det (outward (a p)) (A e₁) (A e₂)

def twist (x : S) : Bool := by
  classical
  exact decide (polar (WallSwitch.patch x) 0 < 0)

def pressure (f : Map) (a : P → S) (p : P) (v : Y) :=
  let A := fderiv ℝ (f ∘ a) p
  det v (A e₁) (A e₂)

def Kit.velocity (K : Kit) (i : J) :=
  deriv (fun q => K.tube i (q,0)) (K.stop i)

def Signed (f : Map) (K : Kit) (i : J) (b : Bool) : Prop :=
  0 < -orientation b * pressure f (K.foot i) 0 (K.velocity i) * polar (K.foot i) 0

def Kit.bits (f : Map) (K : Kit) (i : J) : Bool := by
  classical
  exact decide (0 < pressure f (K.foot i) 0 (K.velocity i) * polar (K.foot i) 0)

theorem Signed.eq {f : Map} {K : Kit} {i : J} {b : Bool} (h : Signed f K i b) :
    Kit.bits f K i = b := by
  cases b <;> simp [Signed,orientation,Kit.bits] at * <;> linarith

end SphereQ.Attachments
end
