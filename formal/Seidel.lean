import SphereClassification
import QuestionOneEight

/-!
# Two regular homotopy classes in Euclidean coordinates

For every smooth immersion with fewer than four points in each fiber
there is exactly one choice of standard representative. All intermediate
maps are smooth immersions with that same fiber bound. The homotopy is
jointly smooth in the real parameter and source point.
-/
noncomputable section
open Set Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Seidel

variable {f g : S → V}

theorem joined_of_deforms (h : Deforms f g) :
    Joined univ (coordinates ∘ f) (coordinates ∘ g) := by
  obtain ⟨H,hs,h0,h1,hg⟩ := h
  exact ⟨fun t => coordinates ∘ H t,⟨(coordinates.contMDiff (n:=∞)).comp hs,
    fun t => to_good (hg t)⟩,by simp only [h0],by simp only [h1]⟩

theorem deforms_iff :
    Deforms f g ↔ Joined univ (coordinates ∘ f) (coordinates ∘ g) := by
  refine ⟨joined_of_deforms,fun h => ?_⟩
  have hj := deforms_of_joined h
  have he (k : S → V) : vector ∘ coordinates ∘ k = k := funext fun p => vec_coord (k p)
  rwa [he,he] at hj

theorem no_eversion : ¬Deforms inclusion antipodal := by
  intro h
  rw [inclusion_eq,antipodal_eq] at h
  have hh := joined_of_deforms h
  have he (k : Map) : coordinates ∘ vector ∘ k = k := funext fun p => coord_vec (k p)
  rw [he,he] at hh
  exact separation hh

def representative (b : Bool) : S → V := if b then inclusion else antipodal

theorem representatives (b : Bool) : Admissible (representative b) := by
  cases b
  · change Admissible antipodal
    rw [antipodal_eq]
    exact to_admissible ne.property
  change Admissible inclusion
  rw [inclusion_eq]
  exact to_admissible e.property

theorem unique_representative (hf : Admissible f) :
    ∃! b : Bool, Deforms f (representative b) := by
  have hout : coordinates ∘ inclusion = outward := rfl
  have hin : coordinates ∘ antipodal = inward := by
    rw [antipodal_eq]
    exact funext fun p => coord_vec _
  have htrue : Deforms f (representative true) ↔ Joined univ (coordinates ∘ f) outward := by
    rw [deforms_iff,show representative true = inclusion from rfl,hout]
  have hfalse : Deforms f (representative false) ↔ Joined univ (coordinates ∘ f) inward := by
    rw [deforms_iff,show representative false = antipodal from rfl,hin]
  rcases two_classes.2 _ (to_good hf) with h|h
  · refine ⟨true,htrue.mpr h,?_⟩
    rintro (_|_) he
    · exact (separation (h.symm.trans (hfalse.mp he))).elim
    rfl
  refine ⟨false,hfalse.mpr h,?_⟩
  rintro (_|_) he
  · rfl
  exact (separation ((htrue.mp he).symm.trans h)).elim

/-- A formulation using only the Euclidean immersion predicate, fiber
sets and smoothness of the witnessing regular homotopies. -/
theorem classification :
    ∀ f : S → V, Immersion (𝓡 2) 𝓘(ℝ,V) f ∞ →
      (∀ y, {x | f x = y}.encard < 4) →
      ∃! b : Bool, ∃ H : ℝ → S → V,
        ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,V) ∞ (uncurry H) ∧
        H 0 = f ∧ H 1 = (fun x => if b then x.val else -x.val) ∧
        ∀ t, Immersion (𝓡 2) 𝓘(ℝ,V) (H t) ∞ ∧ ∀ y, {x | H t x = y}.encard < 4 := by
  intro f hf hh
  have he : ∀ b : Bool, (fun x : S => if b then x.val else -x.val) = representative b := by
    intro b;cases b <;> rfl
  simp_rw [he]
  exact unique_representative ⟨hf,hh⟩

end SphereQ.Seidel
end
#print axioms SphereQ.Seidel.no_eversion
#print axioms SphereQ.Seidel.representatives
#print axioms SphereQ.Seidel.unique_representative
#print axioms SphereQ.Seidel.classification
