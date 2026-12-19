import RelativeCyclicMovie

/-!
# Complete cyclic comparison with all four rims fixed to the same motion

For either direction we retain the original clocks on the moving
rims. At the terminal slice, the three inner tips have the specified
cyclic assignment, with the chosen coorientations if all three signs
are equal. The fourth disk has exactly the original terminal image.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK complete)
open scoped ContDiff Topology
namespace SphereQ.Relative.Cycle
open Model (height initial tips bubble)

structure Cyclic (a : Fin 3 → ℝ) (L η : ℝ) (b : Bool) (c : Fin 3 → ℝ)
    (F : TripleFilm) (G : Params → Pt) : Prop where
  prescribed : Prescribed (60*L) a (height L) F G
  avoids : NoFour (60*L) (height L) F G
  regular₃ : ∀ i, ChartMovie.RegularSheet (fun t => sheets F t i)
  regular₄ : ChartMovie.RegularSheet (slice G)
  start₃ : sheets F 0 = original
  start₄ : slice G 0 = initial a L
  terminal : ∀ i x, inside L x →
    (x ∈ sheets F 1 i '' footprint (60*L) 0 ↔ x ∈ tips L η (label b i) '' footprint (60*L) 0)
  orientation : ∀ i q, inside L (tips L η i q) →
    c i • normal (sheets F 1) i q = c (label b i) • normal (tips L η) (label b i) (source b i q)
  unchanged : ∀ i q, (5*L/12)^2 ≤ normSq (tips L η i q - pole L) →
    sheets F 1 i q = tips L η i q
  fourth_image : slice G 1 '' footprint (60*L) (20*L) =
    bubble a L η '' footprint (60*L) (20*L)
  fourth_fixed : ∀ q, (5*L/12)^2 ≤ normSq (bubble a L η q - pole L) →
    slice G 1 q = bubble a L η q

variable {a c : Fin 3 → ℝ} {L η : ℝ} {M : ChartMovie.Event}

theorem cyclic (ha : signOK a) (hL : 0 < L) (hη : widthOK L η)
    (h : ChartMovie.LocalComparison a L η M) (b : Bool) (hc : ∀ i j, c i = c j) :
    Cyclic a L η b c (firstFilm M b L) (lastFilm M b L) := by
  obtain ⟨hs,ht⟩ := start h b
  obtain ⟨hu,hv⟩ := finish h b
  refine ⟨prescribed ha hL h b,no_four h b,ordinary_regular h b,fourth_regular h b,hs,ht,
    ?_,?_,?_,?_,?_⟩
  · rw [hu]; exact fun i _ hx => assigned_images hL hη b i hx
  · rw [hu]
    intro i q hq
    rw [hc i (label b i),assigned_normal hL hη b hq]
  · rw [hu]
    exact fun _ _ hq => move_outer hL _ hq
  · rw [hv]; exact bubble_image ha hL hη _ _ _
  rw [hv]
  exact fun _ hq => move_outer hL _ hq

theorem both_directions (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hc : ∀ i j, c i = c j) :
    ∀ b, ∃ F G, Cyclic a L η b c F G :=
  fun b => ⟨_,_,cyclic ha hL he (ChartMovie.local_comparison hL he ha) b hc⟩

end SphereQ.Relative.Cycle
end
#print axioms SphereQ.Relative.Cycle.both_directions
