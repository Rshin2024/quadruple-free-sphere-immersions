import RelationPair

/-!
# Relations on the actual punctured-target classes

Only the three geometric evaluations in RelationData are inputs. The
proof builds the tests on one sphere, constructs disjoint supports for
commutation, counts the two event types and proves all the relations.
The Boolean function w compensates for the orientation convention at
each individual stereographic chart.
-/

noncomputable section
namespace SphereQ.Insertion

variable {a : Y} {D : Operations a} {w : S → Bool}

theorem collapse (h : Evaluate D w) :
    Function.Involutive (D 0 false) ∧
      ∀ m β, Available m β → D m β = D 0 false :=
  h.collapse_of_commute (fun _ _ => h.commute)

theorem Evaluate.common (h : Evaluate D w) (c : FourBits) (k : Fin 4) :
    D (count c) (c k) = D 0 false := (collapse h).2 _ _ (available c k)

theorem Evaluate.cancel (h : Evaluate D w) (c d : FourBits) (k l : Fin 4) (x : Pointed a) :
    D (count c) (c k) (D (count d) (d l) x) = x := by
  rw [h.common c k,h.common d l]
  exact (collapse h).1 x

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.disjoint_windows
#print axioms SphereQ.Insertion.Evaluate.commute
#print axioms SphereQ.Insertion.Evaluate.involutive
#print axioms SphereQ.Insertion.Evaluate.loop
#print axioms SphereQ.Insertion.collapse
#print axioms SphereQ.Insertion.Evaluate.cancel
