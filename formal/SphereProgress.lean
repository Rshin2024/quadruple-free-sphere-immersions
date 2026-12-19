import MarkedComparison
import SphereStatement
import SmaleConnectivity
import SpinField
import SwitchRealized
import TestSpheres
import EventChamber

/-!
# Global formalization of sphere immersions

This entry point ties together the verified constructions. The target is
SphereQ.TwoPathComponents. The equivalence target_iff is NOT a proof of
either side. See README.md for the list of open mathematical inputs.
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
