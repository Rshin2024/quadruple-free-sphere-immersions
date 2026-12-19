import SphereProgress

/-!
# A self-contained statement of the classification

Read the four definitions and the two theorem statements below.
They use only standard Euclidean, manifold and topological notions.
The proof terms call the formalization through the comparison lemmas
in this file.
-/

noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace StatementCheck

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : Space) 1)

def Admissible (f : Sphere → Space) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ f ∧
  (∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ,Space) f x)) ∧
  ∀ x y z w, f x = f y → f x = f z → f x = f w →
    x = y ∨ x = z ∨ x = w ∨ y = z ∨ y = w ∨ z = w

def Deforms (f g : Sphere → Space) : Prop :=
  ∃ H : ℝ → Sphere → Space,
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,Space) ∞ (uncurry H) ∧
    H 0 = f ∧ H 1 = g ∧ ∀ t ∈ Icc (0:ℝ) 1, Admissible (H t)

section Comparison

private theorem equivalent {f : Sphere → Space} :
    Admissible f ↔ SphereQ.Seidel.Admissible f := by
  constructor
  · rintro ⟨hs,hi,h⟩
    have him : Immersion (𝓡 2) 𝓘(ℝ,Space) f ∞ := ⟨hs,hi⟩
    have hfree : SphereQ.Free (SphereQ.coordinates ∘ f) := by
      rintro u p ⟨hp,he⟩
      have h0 (i) : f (p 0) = f (p i) := SphereQ.coords_inj ((he 0).trans (he i).symm)
      have bad := h _ _ _ _ (h0 1) (h0 2) (h0 3)
      rcases bad with e|e|e|e|e|e <;> exact (by have := hp e; revert this; decide)
    have hg : SphereQ.Good univ (SphereQ.coordinates ∘ f) :=
      ⟨SphereQ.immersion_to_coords f him,hfree,fun _ => mem_univ _⟩
    have hv := SphereQ.Seidel.to_admissible hg
    rwa [show SphereQ.vector ∘ SphereQ.coordinates ∘ f = f from
      funext (fun _ => SphereQ.vec_coord _)] at hv
  intro h
  refine ⟨h.1.contMDiff,h.1.diff_injective,?_⟩
  intro x y z w e₁ e₂ e₃
  by_contra! hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd
  have hi : Injective ![x,y,z,w] := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]
  apply (SphereQ.Seidel.to_good h).free (SphereQ.coordinates (f x)) ![x,y,z,w]
  refine ⟨hi,fun i => ?_⟩
  fin_cases i
  · rfl
  · exact congrArg SphereQ.coordinates e₁.symm
  · exact congrArg SphereQ.coordinates e₂.symm
  exact congrArg SphereQ.coordinates e₃.symm

private theorem interval {f g : Sphere → Space} :
    Deforms f g ↔ SphereQ.Seidel.Deforms f g := by
  constructor
  · rintro ⟨H,hs,h₀,h₁,h⟩
    let φ := Real.smoothTransition
    have hm (t : ℝ) : φ t ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
    refine ⟨fun t => H (φ t),?_,by simpa [φ],by simpa [φ],
      fun t => equivalent.mp (h (φ t) (hm t))⟩
    exact hs.comp (f:=fun p : ℝ × Sphere => (φ p.1,p.2))
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  rintro ⟨H,hs,h₀,h₁,h⟩
  exact ⟨H,hs,h₀,h₁,fun t _ => equivalent.mpr (h t)⟩

end Comparison

/-- Every admissible immersion reaches exactly one of the two
parametrized unit spheres. -/
theorem classification (f : Sphere → Space) (hf : Admissible f) :
    ∃! b : Bool, Deforms f (fun x => if b then x.val else -x.val) := by
  have he (b : Bool) : (fun x : Sphere => if b then x.val else -x.val) =
      SphereQ.Seidel.representative b := by cases b <;> rfl
  simp_rw [he,interval]
  exact SphereQ.Seidel.unique_representative (equivalent.mp hf)

/-- In particular, reaching an embedded sphere never requires a
quadruple point if the starting map has none. -/
theorem embedding_endpoint (f : Sphere → Space) (hf : Admissible f) :
    ∃ g : Sphere → Space, IsEmbedding g ∧ Deforms f g := by
  obtain ⟨b,hb,_⟩ := classification f hf
  refine ⟨_,?_,hb⟩
  cases b
  · exact SphereQ.Seidel.antipodal_embedding
  exact IsEmbedding.subtypeVal

end StatementCheck
end
#print axioms StatementCheck.classification
#print axioms StatementCheck.embedding_endpoint
