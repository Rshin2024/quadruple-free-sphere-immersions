import MarkedComparison
import SphereStatement
import SmaleConnectivity
import SpinField
import SwitchRealized
import TestSpheres
import EventChamber
import SphereMinimum
import RouteRelative
import Tube
import MountSigned
import Access
import PlaceAngles
import Room
import Sleeve
import Relation
import Pass
import DescentData
import QuestionOneSix
import Lobes
import Morin
import EversionLowerDegree
import Seidel

/-!
# Quadruple-free regular homotopy of immersed spheres

The classification is proved in SphereClassification.lean. The
Euclidean statement in Seidel.lean unfolds the fiber bound and the
regular homotopy relation. QuestionOneEight.lean identifies the
particular circular two-lobed spheres and their deformation.
-/
#print axioms SphereQ.smale
#print axioms SphereQ.connected_immersion_space
#print axioms SphereQ.path_iff_regular
#print axioms SphereQ.open_admissible
#print axioms SphereQ.cross
#print axioms SphereQ.event_chain
#print axioms WallSwitch.change_of_chamber
#print axioms TestSpheres.existence
#print axioms TestSpheres.ordered_replacements
#print axioms SphereQ.target_iff
#print axioms SphereQ.relative_general_position
#print axioms SphereQ.insertion_chain_connected
#print axioms SphereQ.Access.generic_in_class
#print axioms SphereQ.Route.route
#print axioms SphereQ.Tubes.synthesis
#print axioms Mount.Window.four_cross
#print axioms Mount.Window.five_cross
#print axioms SphereQ.classification_of
#print axioms SphereQ.placement_connected
#print axioms SphereQ.Convert.crossing_kit
#print axioms SphereQ.Attachments.Sized.identify
#print axioms SphereQ.Attachments.Sweep.transport
#print axioms SphereQ.Attachments.align
#print axioms SphereQ.Attachments.Pass.both_sides
#print axioms SphereQ.Rooms.connect
#print axioms SphereQ.Sleeves.Input.build
#print axioms SphereQ.Insertion.collapse
#print axioms SphereQ.Attachments.normalized_transport
#print axioms SphereQ.pointed_uniqueness
#print axioms SphereQ.cancellation
#print axioms SphereQ.component_surjection
#print axioms SphereQ.no_more_than_two
#print axioms SphereQ.Seidel.question_1_6
#print axioms SphereQ.even_join
#print axioms SphereQ.sharp_count
#print axioms SphereQ.classification_iff_separation
#print axioms SphereQ.Lobes.seidel
#print axioms SphereQ.Lobes.Round.component_eq
#print axioms SphereQ.Lobes.Round.oriented
#print axioms SphereQ.Boundary.signed_boundary
#print axioms SphereQ.Morin.eversion
#print axioms SphereQ.Morin.reduce_separation
#print axioms SphereQ.Loops.square_parity
#print axioms SphereQ.Loops.pulse_induction
#print axioms SphereQ.loop_even
#print axioms SphereQ.one_crossing_eversion
#print axioms SphereQ.separation
#print axioms SphereQ.every_eversion
#print axioms SphereQ.two_classes
#print axioms SphereQ.exactly_two
#print axioms SphereQ.component_count
#print axioms SphereQ.distinct_components
#print axioms SphereQ.parity
#print axioms SphereQ.classification
#print axioms SphereQ.Seidel.question_1_8
#print axioms SphereQ.Seidel.classification
