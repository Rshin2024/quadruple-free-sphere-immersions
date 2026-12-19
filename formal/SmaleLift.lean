import SmaleDeform
import Lift
import Spin

/-!
# Removing the rotation part of a formal derivative on S²

The spin lift of the field is global on S². The contraction takes place
in the punctured four-space, so the polynomial rotation formula gives
injective linear maps even off the unit sphere.
-/
noncomputable section
open Set Function
open scoped Manifold Topology ContDiff
namespace SphereQ

theorem rotate_to_identity {B : S → Mat} (hB : field B) (hr : ∀ x, Rot (B x)) :
    FieldPath B identField := by
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,LineMap) ∞ (pick ∘ B) :=
    pick_smooth.contMDiff.comp hB
  obtain ⟨q,hq,hv,hn⟩ := spin_lift _ hs fun x => pick_lines (hr x)
  obtain ⟨J,hJ,h0,h1,h2⟩ := spin_contract q hq hn
  refine ⟨fun t x => spin (J t x),spin_smooth.contMDiff.comp hJ,?_,?_,?_⟩
  · intro t x v _ he
    exact spin_injective _ (h0 t x) (he.trans (map_zero _).symm)
  · funext x
    change spin (J 0 x) = B x
    rw [h1]
    exact spin_pick (hr x) (hv x) (hn x)
  · funext x
    change spin (J 1 x) = identField x
    rw [h2]
    exact spin_identity

/-- The two fields need only be equal on tangents at the endpoints,
so a completion and an orthogonalization can be performed separately. -/
theorem deform_to_round {g : S → V} (hg : Immersion (𝓡 2) 𝓘(ℝ,V) g ∞)
    {B : S → Mat} (hB : field B) (hr : ∀ x, Rot (B x))
    (hp : FieldPath (radialD g) B) :
    ∃ F : Movie, Regular F ∧ F 0 = coordinates ∘ g ∧ F 1 = outward :=
  regular_from_field hg.contMDiff (hp.trans (rotate_to_identity hB hr))

end SphereQ
end
#print axioms SphereQ.rotate_to_identity
#print axioms SphereQ.deform_to_round
