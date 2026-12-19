import SeidelBound

/-!
An expanded statement of the answer to Question 1.6.  The three maps
have the standard unit sphere as domain and take values in three real
coordinates. Neither genericity nor the eversion obstruction is assumed.
The proof unfolds the definitions of the packaged theorem.
-/
open Set Metric Function
open scoped Manifold ContDiff
namespace Reading

abbrev Sphere := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev Target := ℝ × ℝ × ℝ

def Admissible (f : Sphere → Target) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ,Target) ∞ f ∧
  (∀ x, Injective (mvfderiv (𝓡 2) f x)) ∧
  ∀ y (p : Fin 4 → Sphere), Injective p → ¬ ∀ i, f (p i) = y

def Deforms (f g : Sphere → Target) : Prop :=
  ∃ H : ℝ → Sphere → Target,
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,Target) ∞ (uncurry H) ∧
    H 0 = f ∧ H 1 = g ∧ ∀ t, Admissible (H t)

private theorem good {f : Sphere → Target} (hf : Admissible f) :
    SphereQ.Good univ f :=
  ⟨⟨hf.1,hf.2.1⟩,fun y p h => hf.2.2 y p h.1 h.2,fun _ => mem_univ _⟩

private theorem deform {f g : Sphere → Target} (h : SphereQ.Joined univ f g) :
    Deforms f g := by
  obtain ⟨H,hH,hf,hg⟩ := h
  refine ⟨H,hH.smooth,hf,hg,fun t => ?_⟩
  have a := hH.good t
  exact ⟨a.imm.1,a.imm.2,fun y p hi he => a.free y p ⟨hi,he⟩⟩

theorem answer (f g h : Sphere → Target)
    (hf : Admissible f) (hg : Admissible g) (hh : Admissible h) :
    Deforms f g ∨ Deforms f h ∨ Deforms g h :=
  (SphereQ.SeidelBound.three_immersions f g h (good hf) (good hg) (good hh)).imp
    deform (Or.imp deform deform)

end Reading
#print axioms Reading.answer
