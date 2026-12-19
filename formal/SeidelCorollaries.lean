import Seidel

/-!
# Consequences for embedded endpoints

Every admissible immersion can be joined to an embedding. In particular
the existence question for a drawn profile is independent of which
smooth realization of the profile is taken. The stronger assertion
identifying the inward endpoint is proved for the specified models.
-/
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace SphereQ.Seidel

theorem deforms_to_embedding {f : S → V} (hf : Admissible f) :
    ∃ g : S → V, IsEmbedding g ∧ Deforms f g := by
  obtain ⟨b,hb,_⟩ := unique_representative hf
  refine ⟨representative b,?_,hb⟩
  cases b
  · exact antipodal_embedding
  exact IsEmbedding.subtypeVal

theorem round_no_third (R : Lobes.Round) {x y z : S} (hne : x ≠ y)
    (hxy : lobes R x = lobes R y) (hxz : lobes R x = lobes R z) : z = x ∨ z = y :=
  R.no_third hne (vec_inj hxy) (vec_inj hxz)

theorem round_not_outward (R : Lobes.Round) : ¬Deforms (lobes R) inclusion := by
  intro hh
  have h₀ : Deforms (lobes R) (representative false) := round_deforms R
  have h₁ : Deforms (lobes R) (representative true) := hh
  exact Bool.false_ne_true ((unique_representative (round_admissible R)).unique h₀ h₁)

theorem ordinary_parity {f g : Map} {k l : ℕ} (hf : Good univ f) (hg : Good univ g)
    (hk : k ∈ counts f g) (hl : l ∈ counts f g) : k%2 = l%2 := by
  have h (n : ℕ) (hn : n ∈ counts f g) : Joined univ f g ↔ n%2 = 0 := by
    obtain ⟨F,hr,ht,e0,e1,he⟩ := hn
    rw [← e0,← e1,← he]
    exact parity hr zero_le_one ht (by rw [e0];exact hf.free) (by rw [e1];exact hg.free)
  have he := (h k hk).symm.trans (h l hl)
  omega

end SphereQ.Seidel
end
#print axioms SphereQ.Seidel.deforms_to_embedding
#print axioms SphereQ.Seidel.round_no_third
#print axioms SphereQ.Seidel.round_not_outward
#print axioms SphereQ.Seidel.ordinary_parity
