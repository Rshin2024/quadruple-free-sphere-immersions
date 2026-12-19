import ParityCount
import EversionLowerTie

/-!
# Parity invariance under a regular two-parameter deformation

The deformation need not be generic. Its entire boundary is fixed
during a perturbation that makes the ordering faces regular. Boundary
conservation counts the two end movies, with all the other faces
contributing zero modulo two.
-/
noncomputable section
namespace SphereQ.Loops

/-- Two transverse movies in the same relative regular homotopy class
have quadruple-event counts congruent modulo two. -/
theorem square_parity : SquareParity := by
  intro F G hF hG ht hu ha hb he
  obtain ⟨H,h,hd,hg⟩ := Parity.perturbation hF hG ht hu ha hb he
  have p : Parity.Packet F G H h := ⟨hF,hG,ht,hu,ha,hb,hd,hg⟩
  exact p.parity

end SphereQ.Loops
end
#print axioms SphereQ.Loops.square_parity
