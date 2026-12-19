import SmaleLift
import Ortho
import SpherePath

/-!
# Unrestricted regular connectivity of immersed 2-spheres

For every smooth immersion we build a formal path from its derivative
to the derivative of the inclusion. Completion of the radial matrix,
positive orthogonalization, a global spin lift and an omitted direction
supply the path. The parametric h-principle produces the genuine homotopy.
No statement of Smale's classification is an input to these theorems.
-/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace SphereQ

theorem tangent_deformation {g : S → V} (h : Immersion (𝓡 2) 𝓘(ℝ,V) g ∞) :
    FieldPath (radialD g) identField := by
  have hi : ∀ x, Injective (mvfderiv (𝓡 2) g x) := h.diff_injective
  obtain ⟨B,hB,hR,hP⟩ := to_rotation (radialD g)
    (radialD_field h.contMDiff) (radialD_mono h.contMDiff hi) (annihilates h.contMDiff)
  exact hP.trans (rotate_to_identity hB hR)

theorem to_round (f : Map) (hf : Imm f) :
    ∃ F : Movie, Regular F ∧ F 0 = f ∧ F 1 = outward := by
  have h := coords_to_immersion _ hf
  obtain ⟨F,hF,he,h1⟩ := regular_from_field h.contMDiff (tangent_deformation h)
  exact ⟨F,hF,he.trans (funext fun x => coord_vec _),h1⟩

theorem regular_join {F G : Movie} (hf : Regular F) (hg : Regular G) (he : F 1 = G 0) :
    Regular (joinMovie F G) := by
  constructor
  · rintro ⟨t,x⟩
    rcases lt_or_ge t (2/3) with ht|ht
    · have hs := hf.1.retime (φ := fun r => Real.smoothTransition (3*r))
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (gt_mem_nhds ht)] with z hz
      exact congrFun (joinMovie_left he hz) _
    · have hs := hg.1.retime (φ := fun r => Real.smoothTransition (3*r-2))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
          contDiff_const))
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (lt_mem_nhds (by linarith : 1/2 < t))] with z hz
      change joinMovie F G z.1 z.2 = _
      rw [joinMovie, if_neg (not_le.mpr hz)]
      rfl
  · intro t
    unfold joinMovie
    split
    · exact hf.2 _
    · exact hg.2 _

/-- Every pair, without a formal derivative path among the hypotheses. -/
theorem smale {f g : Map} (hf : Imm f) (hg : Imm g) :
    ∃ F : Movie, Regular F ∧ F 0 = f ∧ F 1 = g := by
  obtain ⟨F,hF,h0,h1⟩ := to_round f hf
  obtain ⟨G,hG,k0,k1⟩ := to_round g hg
  let J := fun t : ℝ => G (1-t)
  have hj : Regular J :=
    ⟨hG.1.retime (φ:=fun t => 1-t) (contDiff_const.sub contDiff_id),fun _ => hG.2 _⟩
  have hEq : F 1 = J 0 := by simp [J,k1,h1]
  refine ⟨joinMovie F J, regular_join hF hj hEq,?_,?_⟩
  · simp [joinMovie,h0]
  · norm_num [joinMovie,J]
    exact k0

theorem connected_immersion_space (f g : Surface) (hf : Imm f.map) (hg : Imm g.map) :
    JoinedIn {s : Surface | Imm s.map} f g := by
  obtain ⟨F,hF,h0,h1⟩ := smale hf hg
  refine JoinedIn.ofLine (slices_continuous hF.1).continuousOn
    (surface_ext h0) (surface_ext h1) ?_
  rintro y ⟨t,_,rfl⟩
  exact hF.2 _

end SphereQ
end
#print axioms SphereQ.tangent_deformation
#print axioms SphereQ.to_round
#print axioms SphereQ.smale
#print axioms SphereQ.connected_immersion_space
