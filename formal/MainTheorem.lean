import FullGP
import SeidelCorollaries

/-!
# The statements of the paper

This file collects the conclusions for the smooth topology and for
generic movies, including transversality at the double and triple loci.
The Euclidean statement of the classification is in Seidel.lean.
-/
noncomputable section
open Set Function
namespace SphereQ

theorem generic_connection {f g : Map} (hf : Good univ f) (hg : Good univ g)
    (ha : Access.Generic f) (hb : Access.Generic g) :
    ∃ F, FullGP.Generic F ∧ F 0 = f ∧ F 1 = g := by
  obtain ⟨H,hH,h₀,h₁⟩ := smale hf.imm hg.imm
  obtain ⟨F,hF,h⟩ := FullGP.general_position hH isOpen_univ (fun _ _ => mem_univ _)
    (by rw [h₀];exact hf.free) (by rw [h₁];exact hg.free)
    (by rwa [h₀]) (by rwa [h₁]) zero_lt_one
  exact ⟨F,hF,h.start.trans h₀,h.finish.trans h₁⟩

/-- Theorem 1.1. Finiteness is explicit because Nat.card assigns
zero to an infinite type. -/
theorem theorem_1_1 :
    (Finite Components ∧ Nat.card Components = 2 ∧ component e ≠ component ne) ∧
    (∀ f g : Map, Good univ f → Good univ g → Access.Generic f → Access.Generic g →
      (∃ F, FullGP.Generic F ∧ F 0 = f ∧ F 1 = g) ∧
      (∀ F, FullGP.Generic F → F 0 = f → F 1 = g →
        (Joined univ f g ↔ (times F 0 1).ncard % 2 = 0)) ∧
      (¬Joined univ f g → IsLeast (FullGP.counts f g) 1)) := by
  refine ⟨⟨component_count.1,component_count.2,distinct_components⟩,?_⟩
  intro f g hf hg ha hb
  refine ⟨generic_connection hf hg ha hb,?_,FullGP.sharp_count hf hg ha hb⟩
  rintro F hF rfl rfl
  exact FullGP.parity hF

/-- Corollary 1.2 for the circular models including arbitrarily small
smooth transitions into the bridge. -/
theorem corollary_1_2 (R : Lobes.Round) :
    Joined univ R.surface inward ∧ ¬Joined univ R.surface outward := by
  refine ⟨R.inward_class,fun h => ?_⟩
  exact separation (h.symm.trans R.inward_class)

/-- The existence of an embedded endpoint holds independently of
any choice of meridian representing the two-lobed sphere. -/
theorem embedding_endpoint {f : S → V} (hf : Seidel.Admissible f) :
    ∃ g : S → V, Topology.IsEmbedding g ∧ Seidel.Deforms f g :=
  Seidel.deforms_to_embedding hf

end SphereQ
end
#print axioms SphereQ.generic_connection
#print axioms SphereQ.theorem_1_1
#print axioms SphereQ.corollary_1_2
#print axioms SphereQ.embedding_endpoint
