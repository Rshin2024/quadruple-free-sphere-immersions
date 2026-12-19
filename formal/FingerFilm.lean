import FingerData
import MarkedTime

/-! # A smooth moving disk in the prescribed solid chart -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Tubes (Section)

abbrev Disk := P → Section
abbrev Film := ℝ → Disk

structure FilmOn (K : Shape) (A : Film) : Prop where
  smooth : ∀ t p, ‖p‖ ≤ K.rim → ContDiffAt ℝ ∞ (uncurry A) (t,p)
  rank : ∀ t p, ‖p‖ ≤ K.rim → Injective (fderiv ℝ (A t) p)
  distinct : ∀ t, InjOn (A t) (closedBall 0 K.rim)
  image : ∀ t p, ‖p‖ ≤ K.rim → A t p ∈ K.solid
  collar : ∃ b < K.rim, ∀ t p, ‖p‖ ≤ K.rim → b ≤ ‖p‖ → A t p = (K.stop,p)

variable {u : U} {f : Map}

def Data.play (K : Data u f) (A : Film) : Movie := fun t => K.plug (A t)
def Data.four (K : Data u f) : Fin 4 → S := ![K.points 0,K.points 1,K.points 2,K.foot 0]

/-- At the unique zero only the central material point arrives. Its
axial velocity is nonzero and the spatial differential is transverse
to the axis in the solid chart. -/
structure Passage (A : Film) (R : ℝ) : Prop where
  zero : ∀ t p, ‖p‖ ≤ R → (A t p = 0 ↔ t = 1/2 ∧ p = 0)
  speed : ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℝ × P,
    (fderiv ℝ (uncurry A) (1/2,0) z).1 = c*z.1

end SphereQ.Finger
end
