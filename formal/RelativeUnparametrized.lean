import RelativeImages

/-!
# Obstruction for embedded ends specified by their labelled images

This is the disk comparison in which feet and rim positions are kept
fixed. The statement requires no agreement of interior source points.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK complete)
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

variable {L η : ℝ} {a : Fin 3 → ℝ} {F : TripleFilm} {G : Params → Pt} {h : ℝ → ℝ}

theorem initial_model (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ModelEnd (60*L) (-20*L) a original (initial a L) := by
  have h := ChartMovie.local_comparison hL he ha
  have h₀ (i) : ChartMovie.first (complete hL he a) i (-2) = original i := by
    funext p
    rw [ChartMovie.first,h.start _ le_rfl]
    rfl
  have h₁ : ChartMovie.last (complete hL he a) (-2) = initial a L := by
    rw [← clock_zero]
    exact added_start h
  refine ⟨?_,?_,fun _ _ _ => rfl,fun _ _ => rfl,initial_transverse ha hL he⟩
  · intro i
    have hf := slice_regular (h.retained i) (-2)
    rw [h₀ i] at hf
    refine ⟨hf.1,hf.2.1,hf.2.2,?_,?_⟩
    · intro p
      simp [sphereBall,footprint,normSq_original]
    intro p hp
    rw [normSq_original]
    simpa using hp
  have hg := slice_regular h.added (-2)
  rw [h₁] at hg
  exact ⟨hg.1,hg.2.1,hg.2.2,fun p => by
    rw [initial,sphereBall,mem_ofPred_eq,flat_sq ha]
    rfl,fun p hp => (flat_sq ha p (-20*L)).trans hp⟩

theorem swapped_model (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ModelEnd (60*L) (20*L) a (swapped L η) (bubble a L η) := by
  refine ⟨ordinary_disk hL he,fourth_disk ha hL he,?_,?_,swapped_transverse ha hL he⟩
  · intro i q hq
    apply swapped_collar hL he
    have hm : ¬ ‖q‖ < 60*L := fun hn => hq.2 ((footprint_zero (by positivity) q).mpr hn)
    linarith
  intro q hq
  apply bubble_outer ha hL he
  by_contra! hn
  apply hq.2
  change (20*L)^2 + ‖q‖^2 < (60*L)^2
  linarith [(sq_lt_sq₀ (norm_nonneg _) hL.le).mpr hn,sq_pos_of_pos hL]

theorem image_obstruction (hL : 0 < L) (he : widthOK L η)
    (H : Prescribed (60*L) a h F G) (h₀ : h 0 = -20*L) (h₁ : h 1 = 20*L)
    (hi : SameImages (60*L) (-20*L) (sheets F 0) (slice G 0) original (initial a L))
    (hf : SameImages (60*L) (20*L) (sheets F 1) (slice G 1) (swapped L η) (bubble a L η)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ x ∈ sphereBall (60*L), MeetsAll (60*L) (h t) (sheets F t) (slice G t) x := by
  have S := initial_model H.signs hL he
  have T := swapped_model H.signs hL he
  obtain ⟨_,_,hS⟩ := derive_readback H ⟨le_rfl,zero_le_one⟩ h₀ S hi
  obtain ⟨_,_,hT⟩ := derive_readback H ⟨zero_le_one,le_rfl⟩ h₁ T hf
  let c := fun _ : Fin 3 => (1:ℝ)
  have hc : ∀ i, c i ≠ 0 := fun _ => one_ne_zero
  have hσ : MarkedAdditional.Signs 1 := .inr rfl
  have hn : diskWeight (60*L) (h 0) (sheets F 0) (slice G 0) c (-1) ≠
      diskWeight (60*L) (h 1) (sheets F 1) (slice G 1) c (-1) := by
    rw [h₀,h₁,hS.weight_eq S hi,hT.weight_eq T hf]
    exact Ne.symm (swap_delta H.signs hL he hσ hc rfl).2.2.2
  obtain ⟨t,hti,x,hx⟩ := H.obstruction (by rw [h₀]; exact hS.transfer S hi)
    (by rw [h₁]; exact hT.transfer T hf) hc (.inl rfl) hn
  have hz : t ≠ 0 := by
    intro h
    subst t
    rw [h₀] at hx
    exact initial_safe H.signs hL x (hS.all hx)
  have hy : t ≠ 1 := by
    intro h
    subst t
    rw [h₁] at hx
    exact final_safe H.signs hL he x (hT.all hx)
  refine ⟨t,⟨lt_of_le_of_ne hti.1 hz.symm,lt_of_le_of_ne hti.2 hy⟩,x,?_,hx⟩
  obtain ⟨q,hq,hq'⟩ := hx.2
  exact hq' ▸ H.last.inside (q,t) hq hti

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.image_obstruction
