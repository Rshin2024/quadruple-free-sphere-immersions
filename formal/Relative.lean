import RelativeImageWeight
import RelativeCycles

/-!
# The labelled disk obstruction

The relative intersection number is a sum over ambient points. The
proper disk movie with the prescribed moving boundary conserves it.
The initial and terminal disks in the explicit comparison have equal
weights. Reconnecting two equally signed tips by a radial half-turn
changes that number by twice the signed product and forces a common
point in any comparison with the prescribed rims. The obstruction
still applies to embedded ends specified by their four closed images.

When all three ordinary signs agree, the two cyclic assignments are
realized by explicit regular movies with exactly the same rim clock.
-/

#print axioms SphereQ.Relative.Motion.relative
#print axioms SphereQ.Relative.Prescribed.invariant
#print axioms SphereQ.Relative.Prescribed.obstruction
#print axioms SphereQ.Relative.Model.actual_agreement
#print axioms SphereQ.Relative.Model.separated
#print axioms SphereQ.Relative.Model.swapped_model
#print axioms SphereQ.Relative.Model.swapped_safe
#print axioms SphereQ.Relative.Model.swap_delta
#print axioms SphereQ.Relative.Model.obstruction
#print axioms SphereQ.Relative.Model.image_obstruction
#print axioms SphereQ.Relative.Model.Related.weight_eq
#print axioms SphereQ.Relative.Cycle.both_directions
