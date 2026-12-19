import LoopEquiv
import SphereParity

/-! # The parity comparison for a regular square -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


def SquareParity : Prop :=
  ∀ {F G : Movie}, Regular F → Regular G → TransverseOn F 0 1 → TransverseOn G 0 1 →
    Free (F 0) → Free (F 1) → Equivalent F G →
      (times F 0 1).ncard % 2 = (times G 0 1).ncard % 2

end SphereQ.Loops
end
