import RelativeComparison

/-!
# The initial and terminal triple lists inside the open ball

The retained pole and the two new intersections have unique parameter
triples. We record the full signed determinant at each point. Each
comes from the actual source derivative of the endpoint map.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK complete)
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

def Hit (f : TripleMap) (p : TripleSource) (x : Pt) := ∀ i, f i (p i) = x

variable {L η : ℝ} {a c : Fin 3 → ℝ} {f : TripleMap} {x : Pt} {p q : TripleSource}

theorem Hit.eq (hp : Hit f p x) (hq : Hit f q x) (hi : ∀ i, Injective (f i)) : p = q :=
  funext fun i => hi i ((hp i).trans (hq i).symm)

theorem Hit.common (hp : Hit f p x) {R : ℝ} (hd : p ∈ places (firstDomains R)) :
    Common (firstDomains R) f x := fun i => ⟨p i,hd i,hp i⟩

theorem Hit.difference (hp : Hit f p x) : Relative.difference f p = 0 :=
  (difference_zero _ _).mpr (fun i => (hp i).trans (hp 2).symm)

theorem hit_iff (f : TripleMap) (p : TripleSource) (x : Pt) :
    Hit f p x ↔ difference f p = 0 ∧ image3 f p = x :=
  ⟨fun h => ⟨h.difference,h 2⟩,fun ⟨hz,he⟩ i => ((difference_zero _ _).mp hz i).trans he⟩

theorem initial_transverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    Transverse (60*L) (-20*L) original (initial a L) := by
  have h := ChartMovie.local_comparison hL he ha
  have h₀ (i) : ChartMovie.first (complete hL he a) i (-2) = original i := by
    funext p
    rw [ChartMovie.first,h.start _ le_rfl]
    rfl
  have h₁ : ChartMovie.last (complete hL he a) (-2) = initial a L := by
    have ht := added_start h
    rw [← clock_zero]
    exact ht
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · rw [← h₀ i]
    exact (h.retained i).inj (-2) |>.injOn
  · rw [← h₁]
    exact (h.added.inj (-2)).injOn
  · rw [← h₁]
    exact fun p _ => h.added.rank _ p
  intro p _ _
  simp [det_initial,κ]

theorem old_hit (hL : 0 < L) (he : widthOK L η) :
    Hit (tips L η) (fun _ => 0) (pole 0) := by
  rw [tips_family hL he]
  exact fun i => (old_normal _ i).1

theorem mark_hit (hL : 0 < L) (he : widthOK L η) :
    Hit (tips L η) (fun _ => center L) (pole L) := by
  rw [tips_family hL he]
  exact fun i => ((MarkedRound.family hL (ChartMovie.fine he)).marked (finalActive hL) i).1

theorem tips_hit (hL : 0 < L) (he : widthOK L η) (x : Pt) :
    (∃ p, Hit (tips L η) p x) ↔ x = pole 0 ∨ x = pole L ∨ x = pole (other L) := by
  let D := MarkedRound.family hL (ChartMovie.fine he)
  rw [tips_family hL he]
  have hx : x ∈ three D ↔ x = pole 0 ∨ x = pole L ∨ x = pole (other L) := by
    rw [three_eq hL (ChartMovie.fine he)]
    rfl
  rw [← hx]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨⟨p 0,hp 0⟩,⟨p 1,hp 1⟩,⟨p 2,hp 2⟩⟩
  intro h
  exact ((meets_iff D).mp h).exists

theorem tips_support (hL : 0 < L) (he : widthOK L η) (i) (q : Plane)
    (hx : tips L η i q ≠ original i q) :
    ‖q‖ < 2*L ∧ normSq (tips L η i q) < (2*L)^2 := by
  rw [tips_family hL he] at hx ⊢
  exact (MarkedRound.family hL (ChartMovie.fine he)).support (finalActive hL) i q hx

theorem footprint_zero (hR : 0 < L) (q : Plane) : q ∈ footprint L 0 ↔ ‖q‖ < L := by
  simp [footprint,sq_lt_sq₀ (norm_nonneg q) hR.le]

theorem tips_inside (hL : 0 < L) (he : widthOK L η) (i) (q : Plane) :
    tips L η i q ∈ sphereBall (60*L) ↔ q ∈ footprint (60*L) 0 := by
  rw [footprint_zero (by positivity),sphereBall,mem_ofPred_eq]
  by_cases h : tips L η i q = original i q
  · rw [h,normSq_original,sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  obtain ⟨hq,hx⟩ := tips_support hL he i q h
  exact iff_of_true (by linarith [sq_pos_of_pos hL]) (by linarith)

theorem all_inside (hL : 0 < L) {x : Pt}
    (hx : x = pole 0 ∨ x = pole L ∨ x = pole (other L)) : x ∈ sphereBall (60*L) := by
  have ho := other_bounds hL
  have hh := (sq_le_sq₀ ho.1.le hL.le).mpr ho.2.le
  rcases hx with rfl|rfl|rfl <;> unfold sphereBall normSq pole <;>
    simp only [mem_ofPred_eq] <;> linarith [sq_pos_of_pos hL]

theorem tips_sources (hL : 0 < L) (he : widthOK L η) (hp : Hit (tips L η) p x) :
    p ∈ places (firstDomains (60*L)) := by
  intro i
  rw [firstDomains,← tips_inside hL he i,hp i]
  exact all_inside hL ((tips_hit hL he _).mp ⟨p,hp⟩)

theorem old_det (hL : 0 < L) (he : widthOK L η) (hp : Hit (tips L η) p (pole 0))
    (c : Fin 3 → ℝ) : (ordered (tips L η) c p).det = κ c := by
  rw [hp.eq (old_hit hL he) (tips_inj hL he),tips_family hL he,det_origin]

theorem mark_det (hL : 0 < L) (he : widthOK L η) (hp : Hit (tips L η) p (pole L))
    (c : Fin 3 → ℝ) : (ordered (tips L η) c p).det = κ c := by
  rw [hp.eq (mark_hit hL he) (tips_inj hL he),tips_family hL he,det_mark _ (finalActive hL)]

theorem other_det (hL : 0 < L) (he : widthOK L η)
    (hp : Hit (tips L η) p (pole (other L))) (c : Fin 3 → ℝ) :
    ∃ d : ℝ, 0 < d ∧ (ordered (tips L η) c p).det = -d * κ c := by
  rw [tips_family hL he] at hp ⊢
  exact det_other hL (ChartMovie.fine he) c hp

theorem tips_det_ne (hL : 0 < L) (he : widthOK L η) (hp : Hit (tips L η) p x) :
    (ordered (tips L η) (fun _ => 1) p).det ≠ 0 := by
  rcases (tips_hit hL he x).mp ⟨p,hp⟩ with rfl|rfl|rfl
  · simp [old_det hL he hp,κ]
  · simp [mark_det hL he hp,κ]
  obtain ⟨d,hd,heq⟩ := other_det hL he hp (fun _ => 1)
  simp [heq,κ,hd.ne']

theorem final_transverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    Transverse (60*L) (20*L) (tips L η) (bubble a L η) :=
  ⟨fun i => (tips_inj hL he i).injOn,(bubble_regular ha hL he).2.1.injOn,
    fun p _ => (bubble_regular ha hL he).2.2 p,
    fun p _ hz => tips_det_ne hL he ((hit_iff _ p _).mpr ⟨hz,rfl⟩)⟩

theorem actual_agreement (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    {c : Fin 3 → ℝ} {ε : ℝ} (hc : ∀ i, c i ≠ 0) (hε : MarkedAdditional.Signs ε) :
    diskWeight (60*L) (-20*L) original (initial a L) c ε =
      diskWeight (60*L) (20*L) (tips L η) (bubble a L η) c ε := by
  have h := ChartMovie.local_comparison hL he ha
  have h₀ : Transverse (60*L) (height L 0) (sheets (retainedFilm (complete hL he a)) 0)
      (slice (addedFilm (complete hL he a)) 0) := by
    rw [height_zero,retained_start h,added_start h]
    exact initial_transverse ha hL he
  have h₁ : Transverse (60*L) (height L 1) (sheets (retainedFilm (complete hL he a)) 1)
      (slice (addedFilm (complete hL he a)) 1) := by
    rw [height_one,retained_finish h,added_finish h]
    exact final_transverse ha hL he
  have hw := (prescribed ha hL h).invariant (no_four h) h₀ h₁ hc hε
  rwa [height_zero,retained_start h,added_start h,height_one,retained_finish h,added_finish h] at hw

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.actual_agreement
