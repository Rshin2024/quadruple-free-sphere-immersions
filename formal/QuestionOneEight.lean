import QuestionOneSix
import Lobes

/-!
# A circular two-lobed sphere deforming to an embedding

The two unit circles can have any prescribed overlap, and the rounding
neighborhoods can be made arbitrarily small. The source parametrization
and the coorientations are those of Lobes.Round.oriented.
-/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace SphereQ.Seidel
open Lobes (Round)

def inclusion (x : S) : V := x.val
def antipodal (x : S) : V := -x.val
def lobes (R : Round) : S → V := vector ∘ R.surface

theorem antipodal_eq : antipodal = vector ∘ inward := by
  funext x
  simp [antipodal,inward,outward]

theorem inclusion_eq : inclusion = vector ∘ outward := by
  funext x
  exact (vec_coord x.val).symm

theorem antipodal_embedding : IsEmbedding antipodal := by
  have hc : Continuous antipodal := continuous_subtype_val.neg
  exact (hc.isClosedEmbedding (by
    intro x y he;exact Subtype.ext (neg_injective he))).isEmbedding

theorem round_admissible (R : Round) : Admissible (lobes R) := to_admissible R.good

theorem round_deforms (R : Round) : Deforms (lobes R) antipodal := by
  rw [antipodal_eq]
  exact deforms_of_joined R.inward_class

theorem double_fiber (R : Round) (y : V) :
    (∃ x z : S, x ≠ z ∧ {w | lobes R w = y} = ({x,z} : Set S)) ↔
      y 0 = 0 ∧ (y 1)^2 + (y 2)^2 = 1 - R.c^2 := by
  have he (x : S) : lobes R x = y ↔ R.surface x = coordinates y := by
    rw [← coords_inj.eq_iff (a:=lobes R x) (b:=y)]
    rfl
  change _ ↔ coordinates y ∈ R.doubleRing
  rw [← R.one_circle]
  constructor
  · rintro ⟨x,z,hxz,hh⟩
    have hx : x ∈ {w | lobes R w = y} := by rw [hh];simp
    have hz : z ∈ {w | lobes R w = y} := by rw [hh];simp
    exact ⟨x,z,hxz,(he x).mp hx,(he z).mp hz⟩
  rintro ⟨x,z,hxz,hx,hz⟩
  refine ⟨x,z,hxz,?_⟩
  ext w
  rw [mem_ofPred_eq,he,mem_insert_iff,mem_singleton_iff]
  exact ⟨fun h => R.no_third hxz (hx.trans hz.symm) (hx.trans h.symm),
    by rintro (rfl|rfl);exact hx;exact hz⟩

/-- For each of these precise smooth models, a regular homotopy to an
embedded sphere exists with no quadruple point at any time. -/
theorem question_1_8 {c ε : ℝ} (hc : 0 < c) (hu : c < 1) (hε : 0 < ε) :
    ∃ R : Round, R.c = c ∧ R.Small ε ∧ Admissible (lobes R) ∧
      (∀ y : V, (∃ x z : S, x ≠ z ∧ {w | lobes R w = y} = ({x,z} : Set S)) ↔
        y 0 = 0 ∧ (y 1)^2 + (y 2)^2 = 1 - c^2) ∧
      IsEmbedding antipodal ∧ Deforms (lobes R) antipodal := by
  obtain ⟨R,he,hs⟩ := Round.fit hc hu hε
  exact ⟨R,he,hs,round_admissible R,by rw [← he];exact double_fiber R,
    antipodal_embedding,round_deforms R⟩

end SphereQ.Seidel
end
#print axioms SphereQ.Seidel.question_1_8
