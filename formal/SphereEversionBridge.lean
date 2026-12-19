import SphereMaps
import SphereEversion.Global.Immersion

/-!
# Unrestricted eversion

Application of the sphere eversion and parametric h-principle from the
SphereEversion project, with the same source, regularity and coordinates
as the local replacement. No assertion of quadruple avoidance is made.
-/
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace SphereQ

theorem immersion_to_coords (g : S → V)
    (hg : Immersion (𝓡 2) 𝓘(ℝ,V) g ∞) : Imm (⇑coordinates ∘ g) := by
  have hs := hg.contMDiff
  have hd := (coordinates.contMDiff (n:=∞)).comp hs
  refine ⟨hd, fun x => (inj_iff _ x (hd x)).mpr ?_⟩
  have hi := (inj_iff _ x (hs x)).mp (show Injective (mvfderiv (𝓡 2) g x) from
    hg.diff_injective x)
  rw [Function.comp_assoc,fderiv_comp _ coordinates.differentiableAt
    ((stereo_deriv hs x).differentiableAt (by simp)),coordinates.fderiv]
  exact coords_inj.comp hi

theorem coords_to_immersion (g : Map) (hg : Imm g) :
    Immersion (𝓡 2) 𝓘(ℝ,V) (⇑vector ∘ g) ∞ := by
  have hd := (vector.contMDiff (n:=∞)).comp hg.1
  refine ⟨hd, fun x => ?_⟩
  change Injective (mvfderiv (𝓡 2) (⇑vector ∘ g) x)
  rw [inj_iff _ x (hd x)]
  have hi := (inj_iff _ x (hg.1 x)).mp (hg.2 x)
  rw [Function.comp_assoc,fderiv_comp _ vector.differentiableAt
    ((stereo_deriv hg.1 x).differentiableAt (by simp)),vector.fderiv]
  exact vec_inj.comp hi

theorem unrestricted_eversion :
    ∃ F : Movie, Regular F ∧ F 0 = outward ∧ F 1 = inward := by
  obtain ⟨F,hs,h0,h1,hi⟩ := sphere_eversion V
  let G : Movie := fun t => ⇑coordinates ∘ F t
  refine ⟨G,⟨?_,fun t => immersion_to_coords _ (hi t)⟩,?_,?_⟩
  · exact (coordinates.contMDiff (n:=∞)).comp hs
  · funext x
    rw [show G 0 x = coordinates (F 0 x) from rfl,h0]
    rfl
  · funext x
    rw [show G 1 x = coordinates (F 1 x) from rfl,h1,map_neg]
    rfl

end SphereQ
end
#print axioms SphereQ.unrestricted_eversion
