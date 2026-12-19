import CrossingPlacement

/-! # A single fourfold crossing transverse in spacetime -/
noncomputable section
open Set Function ChartMovie.Crossing
namespace SphereQ.MarkedTime

/-- The four trace sheets have zero common tangent. The spatial
projections of triples of conormals can still be dependent. -/
structure Crossing (F : Movie) (t : ℝ) (y : Y) (p : Fin 4 → S) : Prop where
  interior : t ∈ Ioo (0:ℝ) 1
  distinct : Injective p
  value : ∀ i, F t (p i) = y
  full : ∀ x, F t x = y → ∃ i, x = p i
  unique : ∀ s ∈ Icc (0:ℝ) 1, ∀ z q, Coincidence (F s) q z → s = t ∧ z = y
  tangent : ∀ w : World, (∀ i, ∃ v : Patch, GP.tangent F t (p i) v = w) → w = 0

/-- The change of time fixes stationary material and preserves the
image of every material trajectory. -/
def Corrected (F G : Movie) : Prop :=
  Regular G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧ TransverseOn G 0 1 ∧
    (times G 0 1).ncard = 1 ∧
    (∀ x, (∀ t, F t x = F 0 x) → ∀ t, G t x = F 0 x) ∧
    (∀ t x, ∃ s, G t x = F s x)

end SphereQ.MarkedTime
end
