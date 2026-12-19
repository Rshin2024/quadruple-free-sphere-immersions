import SphereMaps

/-! # Interfaces for connecting formal derivatives on the sphere -/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ

abbrev W := EuclideanSpace ℝ (Fin 4)
abbrev Mat := V →L[ℝ] V
abbrev LineMap := W →L[ℝ] W
abbrev Scene := ((𝓘(ℝ,ℝ)).prod (𝓡 2))

def Rot (A : Mat) : Prop :=
    (∀ u v : V, ⟪A u,A v⟫ = ⟪u,v⟫) ∧ 0 < A.det

def field (A : S → Mat) : Prop := ContMDiff (𝓡 2) 𝓘(ℝ,Mat) ∞ A

def BundleMono (A : S → Mat) : Prop :=
  ∀ (x : S) (v : V), ⟪v,x.val⟫ = 0 → A x v = 0 → v = 0

def FieldPath (A B : S → Mat) : Prop :=
  ∃ H : ℝ → S → Mat, ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry H) ∧
    (∀ t, BundleMono (H t)) ∧ H 0 = A ∧ H 1 = B

def SpinLines (A : LineMap) : Prop :=
    (∃ v : W, A v ≠ 0) ∧ ∀ v w : W, A v ≠ 0 → ∃ r : ℝ, A w = r • A v

def identitySpin : W := EuclideanSpace.single 0 1

end SphereQ
end
