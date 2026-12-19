import PlaceAngles
import RelationData

/-!
# Interpreting stationary placement classes

The first property evaluates placements centred in the chamber of the
puncture. The second compares like placements in a common chamber on
the same background, with the puncture removed from the paths.
-/

noncomputable section
open Set
namespace SphereQ.Insertion
open Attachments (Kit Valid Fits Represents Like)

/-- Read an insertion by its sign count and bubble bit in the chamber
of the specified puncture. -/
def Reads {a : Y} (D : Operations a) : Prop :=
  ∀ {f : Map} {K : Kit} {j : Tubes.Width} {x z : Pointed a},
    At ({a}ᶜ) f x → Valid ({a}ᶜ) f K → JoinedIn (range f)ᶜ a K.center →
    Fits K j → Represents ({a}ᶜ) f K j z → z = D (count (K.bits f)) (K.bits f 3) x

/-- A comparison within one chamber of a fixed pointed background. -/
def LocalUnique (a : Y) : Prop :=
  ∀ {f : Map} {K N : Kit} {j k : Tubes.Width} {z w : Pointed a},
    Good ({a}ᶜ) f → Valid ({a}ᶜ) f K → Valid ({a}ᶜ) f N →
    JoinedIn (({a}ᶜ : U) \ range f) K.center N.center →
    Fits K j → Fits N k → Represents ({a}ᶜ) f K j z → Represents ({a}ᶜ) f N k w →
    Like f K f N → z = w

end SphereQ.Insertion
end
