import MotionPuncture
import PlaceAngles

/-! # Target interface for the unit-station transport problem -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open WallSwitch (Ambient)

def NormalizedTransport (a : Y) : Prop :=
  ∀ (f g : Map) (K N : Kit) (F : Movie) (Q : ℝ → Ambient),
    Valid {a}ᶜ f K → Valid {a}ᶜ g N → Aligned f K g N →
    (∀ i, K.stop i = 1) → (∀ i, N.stop i = 1) → Chambers {a}ᶜ f K g N F Q →
    ∃ (G : Movie) (M : ℝ → Kit) (r : ℝ), 0 < r ∧ Allowed {a}ᶜ G ∧
      Sweep {a}ᶜ G M (fun _ => 1) (fun _ => r) ∧ G 0 = f ∧ G 1 = g ∧
      (M 0).tube = K.tube ∧ (M 1).tube = N.tube ∧
      (∀ i p, ‖p‖ ≤ r → (M 0).foot i p = K.foot i p) ∧
      (∀ i p, ‖p‖ ≤ r → (M 1).foot i p = N.foot i p)

end SphereQ.Attachments
end
