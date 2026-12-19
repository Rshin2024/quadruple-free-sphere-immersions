import ParityKernel

/-! # The two end faces are regular in the ambient variables -/
noncomputable section
open Set Filter Function Metric ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

variable {H : Sheet} {h : Height} {z d : E} {F G M : Movie}
  {t : ℝ} {y y' : Y} {p q : Fin 4 → S} {A : World →L[ℝ] Levels}

theorem same_preimages (ho : Ordinary M t y p A) (he : Coincidence (M t) q y') :
    y' = y ∧ range q = range p := by
  have hy : y' = y := Classical.byContradiction fun hn => ho.other y' hn q he.1 he.2
  subst y'
  choose σ hσ using fun i => ho.full (q i) (he.2 i)
  have hi : Injective σ := fun i j e => he.1
    ((hσ i).trans ((congrArg p e).trans (hσ j).symm))
  have hs := Finite.surjective_of_injective hi
  refine ⟨rfl,?_⟩
  have hh : q = p ∘ σ := funext hσ
  rw [hh,hs.range_comp]

theorem kernel_zero (hd : Deformation F G H) (hz : z ∈ region) (he : residual H z = 0)
    (hm : Regular M) (hs : ∀ t, H (z.1,t) = M t)
    (ho : Ordinary M z.2.1 y p A) (hv : fderiv ℝ (residual H) z d = 0)
    (h₀ : d.1 = 0) : d = 0 := by
  obtain ⟨_,hn⟩ := project hz he
  rw [hs] at hn
  have hr := (same_preimages ho hn).2
  choose u hu hu' using kernel_lines hd hz he hm hs hv h₀
  have hz' : (d.2.1,d.2.2.2) = (0 : World) := by
    apply ho.independent
    rw [map_zero]
    funext i
    obtain ⟨k,hk⟩ := (show p i ∈ range (nodes z) by rw [hr];exact mem_range_self _)
    have hI := ho.normal i (d.2.1,u k)
    rw [GP.based_tangent,← hk,hu] at hI
    exact hI
  have ht : d.2.1 = 0 := congrArg Prod.fst hz'
  have hy : d.2.2.2 = 0 := congrArg Prod.snd hz'
  refine Prod.ext h₀ (Prod.ext ht (Prod.ext ?_ hy))
  funext i
  have hh := GP.tangent_injective hm z.2.1 (nodes z i)
    ((hu i).trans (hz'.trans (map_zero _).symm))
  exact hu' i (congrArg Prod.snd hh)

theorem end_rank (hd : Deformation F G H) (hz : z ∈ block H h)
    (hm : Regular M) (hs : ∀ t, H (z.1,t) = M t)
    (ht : TransverseOn M 0 1) {B : E →L[ℝ] ℝ} (hB : ∀ d, B d = 0 → d.1 = 0) :
    Injective ((fderiv ℝ (residual H) z).prod B) := by
  obtain ⟨hr,he,_,hm',_⟩ := mem_block.mp hz
  have hh := (project hr he).2
  rw [hs] at hh
  obtain ⟨y,p,A,ho⟩ := ht z.2.1 ⟨hm',fun h => h _ _ hh⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro d e
  exact kernel_zero hd hr he hm hs ho (congrArg Prod.fst e) (hB d (congrArg Prod.snd e))

theorem left_rank (hd : Deformation F G H) (hz : z ∈ block H h)
    (hf : Regular F) (ht : TransverseOn F 0 1) (he : z.1 = 0) :
    Injective ((fderiv ℝ (residual H) z).prod (fderiv ℝ (tests h (.inl false)) z)) := by
  apply end_rank hd hz hf (by rw [he];exact hd.left) ht
  change ∀ d, fderiv ℝ (@Prod.fst ℝ (ℝ × Points × Y)) z d = 0 → _
  rw [hasFDerivAt_fst.fderiv]
  exact fun _ h => h

theorem right_rank (hd : Deformation F G H) (hz : z ∈ block H h)
    (hg : Regular G) (ht : TransverseOn G 0 1) (he : z.1 = 1) :
    Injective ((fderiv ℝ (residual H) z).prod (fderiv ℝ (tests h (.inl true)) z)) := by
  apply end_rank hd hz hg (by rw [he];exact hd.right) ht
  change ∀ d, fderiv ℝ (fun z : E => 1-z.1) z d = 0 → _
  rw [(hasFDerivAt_fst.const_sub (1:ℝ)).fderiv]
  intro d hh
  exact neg_eq_zero.mp hh

end SphereQ.Parity
end
#print axioms SphereQ.Parity.left_rank
#print axioms SphereQ.Parity.right_rank
