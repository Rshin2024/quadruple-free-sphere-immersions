import SphereUpper

/-!
# Seidel's Question 1.6 in Euclidean coordinates

The space here consists of smooth immersions of the unit two-sphere
into Euclidean three-space. The fiber cardinality is the extended
natural cardinality, so an infinite fiber is excluded as well.
There are no tests for genericity of a map, a movie or its endpoints.
-/
noncomputable section
open Set Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Seidel

/-- Both the immersion condition and the multiplicity bound are literal. -/
def Admissible (f : S → V) : Prop :=
  Immersion (𝓡 2) 𝓘(ℝ,V) f ∞ ∧ ∀ y : V, {x : S | f x = y}.encard < 4

def Deforms (f g : S → V) : Prop :=
  ∃ H : ℝ → S → V,
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,V) ∞ (uncurry H) ∧
    H 0 = f ∧ H 1 = g ∧ ∀ t, Admissible (H t)

theorem card_bound (f : Map) : Free f ↔ ∀ y, {x : S | f x = y}.encard < 4 := by
  have h4 : ENat.card (Fin 4) = 4 := by simp
  constructor
  · intro hf y
    by_contra! hn
    have hi : (univ : Set (Fin 4)).encard ≤ {x : S | f x = y}.encard := by
      rw [encard_univ,h4];exact hn
    let : Nonempty S := ⟨GP.anchor⟩
    obtain ⟨p,hp,hj⟩ := (finite_univ (α:=Fin 4)).exists_injOn_of_encard_le hi
    exact hf y p ⟨injOn_univ.mp hj,fun i => hp (mem_univ i)⟩
  intro hf y p h
  have hs : range p ⊆ {x : S | f x = y} := by
    rintro _ ⟨i,rfl⟩
    exact h.2 i
  exact (hf y).not_ge (h4.symm.trans_le (h.1.encard_range.trans (encard_mono hs)))

theorem to_good {f : S → V} (hf : Admissible f) : Good univ (coordinates ∘ f) := by
  refine ⟨immersion_to_coords _ hf.1,(card_bound _).mpr ?_,fun _ => mem_univ _⟩
  intro y
  have h : {x | (coordinates ∘ f) x = y} = {x | f x = vector y} := by
    ext x; simp [← coords_inj.eq_iff (a:=f x) (b:=vector y)]
  rw [h]
  exact hf.2 _

theorem to_admissible {f : Map} (hf : Good univ f) : Admissible (vector ∘ f) := by
  refine ⟨coords_to_immersion _ hf.imm,fun y => ?_⟩
  have h : {x | (vector ∘ f) x = y} = {x | f x = coordinates y} := by
    ext x; simp [← vec_inj.eq_iff (a:=f x) (b:=coordinates y)]
  rw [h]
  exact (card_bound _).mp hf.free _

theorem deforms_of_joined {f g : Map} (hj : Joined univ f g) :
    Deforms (vector ∘ f) (vector ∘ g) := by
  obtain ⟨F,hF,h0,h1⟩ := hj
  exact ⟨fun t => vector ∘ F t,(vector.contMDiff (n:=∞)).comp hF.smooth,
    by simp only [h0],by simp only [h1],fun t => to_admissible (hF.good t)⟩

/-- Two representatives suffice, one of which is the inclusion.
No eversion obstruction is used. -/
theorem question_1_6 :
    ∃ rep : Bool → S → V, rep true = (fun x => x.val) ∧ (∀ b, Admissible (rep b)) ∧
      ∀ f : S → V, Admissible f → ∃ b, Deforms f (rep b) := by
  obtain ⟨y,hy⟩ := class_pair
  obtain ⟨g,hg⟩ := exists_representative y
  let r : Bool → Objects univ := fun b => if b then e else g
  refine ⟨fun b => vector ∘ (r b).val,?_,fun b => to_admissible (r b).property,?_⟩
  · funext x; exact vec_coord _
  intro f hf
  let x : Objects univ := ⟨coordinates ∘ f,to_good hf⟩
  have hn : ∃ b, cls x = cls (r b) := by
    rcases hy (cls x) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h.trans hg.symm⟩
  obtain ⟨b,hb⟩ := hn
  have hj := deforms_of_joined (classes_eq.mp hb)
  have he : vector ∘ x.val = f := funext fun p => vec_coord (f p)
  rw [he] at hj
  exact ⟨b,hj⟩

end SphereQ.Seidel
end
#print axioms SphereQ.Seidel.card_bound
#print axioms SphereQ.Seidel.question_1_6
