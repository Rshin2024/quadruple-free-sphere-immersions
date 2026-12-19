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

/-!
# Quadruple-free sphere immersions

Seidel.question_1_6 gives two parametrized representatives covering all
quadruple-free smooth regular homotopy classes. The theorem no_more_than_two
states the upper bound in terms of path components. No separation theorem
is needed for this bound.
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
