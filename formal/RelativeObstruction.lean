import RelativeEvaluation
import RelativeGerms

/-!
# A genuine disk obstruction for the swapped endpoint

The swapped maps are regular embedded disks with the original outer
collars. The first two actual images have exchanged their inner tips.
All four maps are free of a common point. Nonetheless every movie
with these endpoint restrictions and the prescribed rims has a
fourfold point at an interior time and in the open ball.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Model

structure Disk (R u : ℝ) (f : Plane → Pt) : Prop where
  smooth : ContDiff ℝ ∞ f
  inj : Injective f
  rank : ∀ p, Injective (fderiv ℝ f p)
  interior : ∀ p, f p ∈ sphereBall R ↔ p ∈ footprint R u
  rim : ∀ p, u^2 + ‖p‖^2 = R^2 → normSq (f p) = R^2

variable {L η : ℝ} {a : Fin 3 → ℝ} {F : TripleFilm} {G : Params → Pt} {h : ℝ → ℝ}

theorem ordinary_disk (hL : 0 < L) (he : widthOK L η) (i) :
    Disk (60*L) 0 (swapped L η i) := by
  obtain ⟨hs,hi,hr⟩ := swapped_regular hL he i
  refine ⟨hs,hi,hr,swapped_inside hL he i,?_⟩
  intro q hq
  have hb : 2*L ≤ ‖q‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    linarith [sq_nonneg L]
  rw [swapped_collar hL he i hb,normSq_original]
  simpa using hq

theorem fourth_disk (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    Disk (60*L) (20*L) (bubble a L η) := by
  obtain ⟨hs,hi,hr⟩ := bubble_regular ha hL he
  have hg := bubble_sheet ha hL he
  refine ⟨hs,hi,hr,?_,?_⟩
  · intro q
    refine ⟨?_,fun hq => hg.inside hq⟩
    intro hx
    rcases le_total L ‖q‖ with hq|hq
    · rw [bubble_outer ha hL he hq,sphereBall,mem_ofPred_eq,flat_sq ha] at hx
      exact hx
    change (20*L)^2 + ‖q‖^2 < (60*L)^2
    linarith [(sq_le_sq₀ (norm_nonneg _) hL.le).mpr hq,sq_pos_of_pos hL]
  intro q hq
  have hb : L ≤ ‖q‖ := (sq_le_sq₀ hL.le (norm_nonneg _)).mp (by linarith [sq_nonneg L])
  rw [bubble_outer ha hL he hb,flat_sq ha,hq]

theorem initial_safe (ha : signOK a) (hL : 0 < L) (x : Pt) :
    ¬ MeetsAll (60*L) (-20*L) original (initial a L) x := by
  rintro ⟨hc,q,_,he⟩
  have hx := original_common (x := x) (fun i => image_subset_range _ _ (hc i))
  have hr := flat_sq ha q (-20*L)
  rw [show flat a (-20*L) q = pole 0 from he.trans hx] at hr
  simp [pole,normSq] at hr
  nlinarith [sq_pos_of_pos hL,sq_nonneg ‖q‖]

theorem final_safe (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (x : Pt) :
    ¬ MeetsAll (60*L) (20*L) (swapped L η) (bubble a L η) x := by
  rintro ⟨hc,q,_,hz⟩
  exact swapped_safe ha hL he x (fun i => image_subset_range _ _ (hc i)) ⟨q,hz⟩

theorem transfer_all {R u : ℝ} {f f' : TripleMap} {g g' : Plane → Pt} {x : Pt}
    (hm : Matches R u f g f' g') (hx : MeetsAll R u f g x) : MeetsAll R u f' g' x :=
  ⟨(hm.common _).mp hx.1,hm.last.image_eq ▸ hx.2⟩

theorem obstruction (hL : 0 < L) (he : widthOK L η)
    (H : Prescribed (60*L) a h F G) (h₀ : h 0 = -20*L) (h₁ : h 1 = 20*L)
    (hi : Matches (60*L) (-20*L) (sheets F 0) (slice G 0) original (initial a L))
    (hf : Matches (60*L) (20*L) (sheets F 1) (slice G 1) (swapped L η) (bubble a L η)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ x ∈ sphereBall (60*L), MeetsAll (60*L) (h t) (sheets F t) (slice G t) x := by
  let c := fun _ : Fin 3 => (1:ℝ)
  have hc : ∀ i, c i ≠ 0 := fun _ => one_ne_zero
  have hσ : MarkedAdditional.Signs 1 := .inr rfl
  have hd := (swap_delta H.signs hL he hσ hc rfl).2.2.2
  have hs := initial_transverse H.signs hL he
  have ht := swapped_transverse H.signs hL he
  have hn : diskWeight (60*L) (h 0) (sheets F 0) (slice G 0) c (-1) ≠
      diskWeight (60*L) (h 1) (sheets F 1) (slice G 1) c (-1) := by
    rw [h₀,h₁,hi.diskWeight hs,hf.diskWeight ht]
    exact Ne.symm hd
  obtain ⟨t,hti,x,hx⟩ := H.obstruction (by rw [h₀]; exact hi.transverse hs)
    (by rw [h₁]; exact hf.transverse ht) hc (.inl rfl) hn
  have hz : t ≠ 0 := by
    intro h
    subst t
    rw [h₀] at hx
    exact initial_safe H.signs hL x (transfer_all hi hx)
  have hy : t ≠ 1 := by
    intro h
    subst t
    rw [h₁] at hx
    exact final_safe H.signs hL he x (transfer_all hf hx)
  refine ⟨t,⟨lt_of_le_of_ne hti.1 hz.symm,lt_of_le_of_ne hti.2 hy⟩,x,?_,hx⟩
  obtain ⟨q,hq,hq'⟩ := hx.2
  exact hq' ▸ H.last.inside (q,t) hq hti

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.obstruction
