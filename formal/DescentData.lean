import SphereParity

/-!
# The pointed uniqueness input

This assertion only concerns placements in the chamber containing the
omitted point. It permits independent choices of all signs and layouts.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ
open Attachments (Kit Fits Valid Represents)
open Tubes (Width)


def PointedUnique : Prop :=
  ∀ (a : Y) {f g : Map} {K N : Kit} {j k : Width} {x y : Classes ({a}ᶜ : U)},
    Good {a}ᶜ f → Good {a}ᶜ g → Joined {a}ᶜ f g →
    Valid {a}ᶜ f K → Valid {a}ᶜ g N →
    JoinedIn (range f)ᶜ a K.center → JoinedIn (range g)ᶜ a N.center →
    Fits K j → Fits N k → Represents {a}ᶜ f K j x → Represents {a}ᶜ g N k y → x = y

end SphereQ
end
