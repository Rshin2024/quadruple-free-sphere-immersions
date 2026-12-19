import RelativeDisks

/-!
# Restricting the verified comparison to the actual event ball

We change the time interval [-2,2] to [0,1] and cut all four parameter
planes by their moving rims on the sphere of radius 60L. The original
support estimate at radius 21L ensures properness and exact boundary
agreement throughout the movie.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK first last target baseline complete coordMap)
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

def clock (t : ℝ) := 4*t-2
def height (L t : ℝ) := ChartMovie.rimQ L (clock t)
def initial (a : Fin 3 → ℝ) (L : ℝ) := flat a (-20*L)
def tips (L η : ℝ) : TripleMap :=
  fun i => disk i L (MarkedRound.model (L/100) η (L/10) L)
def bubble (a : Fin 3 → ℝ) (L η : ℝ) (p : Plane) := coordMap (finalFourth a L η p)

def retainedFilm (M : ChartMovie.Event) : TripleFilm :=
  fun i z => first M i (clock z.2) z.1
def addedFilm (M : ChartMovie.Event) (z : Params) := last M (clock z.2) z.1

theorem clock_zero : clock 0 = -2 := by norm_num [clock]
theorem clock_one : clock 1 = 2 := by norm_num [clock]

theorem height_zero (L : ℝ) : height L 0 = -20*L := by
  simp [height,clock_zero,ChartMovie.rimQ,ChartMovie.bypassTime]

theorem height_one (L : ℝ) : height L 1 = 20*L := by
  unfold height
  rw [clock_one]
  exact ChartMovie.rim_end (Real.smoothTransition.one_of_one_le (by norm_num))

variable {L η t : ℝ} {a : Fin 3 → ℝ} {M : ChartMovie.Event}

theorem timed (hL : 0 < L) : Height (60*L) (height L) := by
  constructor
  · have hc : Continuous clock := by unfold clock; fun_prop
    exact continuous_const.mul ((continuous_const.mul
      (clip_smooth.continuous.comp (hc.add continuous_const))).sub continuous_const)
  intro t _
  obtain ⟨h1,h2⟩ := ChartMovie.unit_step (clock t+2)
  change |20*L*(2*Real.smoothTransition (clock t+2)-1)| < _
  rw [abs_lt]
  constructor <;> nlinarith

theorem retained_start (h : ChartMovie.LocalComparison a L η M) :
    sheets (retainedFilm M) 0 = original := by
  funext i p
  change M (clock 0) (.inl (i,p)) = _
  rw [clock_zero,h.start _ le_rfl]
  rfl

theorem added_start (h : ChartMovie.LocalComparison a L η M) :
    slice (addedFilm M) 0 = initial a L := by
  funext p
  change M (clock 0) (.inr p) = _
  rw [h.start _ clock_zero.le]
  exact congrArg (fun y => flat a y p) (height_zero L)

theorem retained_finish (h : ChartMovie.LocalComparison a L η M) :
    sheets (retainedFilm M) 1 = tips L η := by
  funext i p
  change M (clock 1) (.inl (i,p)) = _
  rw [clock_one,h.finish _ le_rfl]
  rfl

theorem added_finish (h : ChartMovie.LocalComparison a L η M) :
    slice (addedFilm M) 1 = bubble a L η := by
  funext p
  change M (clock 1) (.inr p) = _
  rw [clock_one,h.finish _ le_rfl]
  rfl

theorem retimed {f : ℝ → Plane → Pt} (h : ChartMovie.RegularSheet f) :
    ContDiff ℝ ∞ (fun z : Params => f (clock z.2) z.1) :=
  h.smooth.comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).prodMk contDiff_fst)

theorem small (hL : 0 < L) : (21*L)^2 < (60*L)^2 := by
  linarith [sq_pos_of_pos hL]

theorem prescribed (ha : signOK a) (hL : 0 < L) (h : ChartMovie.LocalComparison a L η M) :
    Prescribed (60*L) a (height L) (retainedFilm M) (addedFilm M) := by
  refine ⟨ha,timed hL,fun i => ⟨(retimed (h.retained i)).contDiffOn,
    (retimed (h.retained i)).continuous.continuousOn,?_⟩,
    ⟨(retimed h.added).contDiffOn,(retimed h.added).continuous.continuousOn,?_⟩,?_,?_⟩
  · intro z hz _
    change normSq (M (clock z.2) (.inl (i,z.1))) < _
    by_cases he : M (clock z.2) (.inl (i,z.1)) = original i z.1
    · rw [he,normSq_original]
      simpa [domain,footprint] using hz
    exact (h.support _ (.inl (i,z.1)) he).2.trans_lt (small hL)
  · intro z hz _
    change normSq (M (clock z.2) (.inr z.1)) < _
    by_cases he : M (clock z.2) (.inr z.1) = flat a (height L z.2) z.1
    · rw [he,flat_sq ha]
      exact hz
    exact (h.support _ (.inr z.1) he).2.trans_lt (small hL)
  · intro i z hz
    by_contra hn
    have h' : normSq (original i z.1) ≤ (21*L)^2 :=
      (h.support (clock z.2) (.inl (i,z.1)) hn).1
    rw [normSq_original] at h'
    have he : ‖z.1‖^2 = (60*L)^2 := by simpa using (edge.mp hz).2
    linarith [small hL]
  intro z hz
  by_contra hn
  have h' : normSq (flat a (height L z.2) z.1) ≤ (21*L)^2 :=
    (h.support (clock z.2) (.inr z.1) hn).1
  rw [flat_sq ha,(edge.mp hz).2] at h'
  exact (small hL).not_ge h'

theorem no_four_world (h : ChartMovie.LocalComparison a L η M) (t : ℝ) (x : Pt)
    (hs : ∀ i, x ∈ range (first M i t)) : x ∉ range (last M t) := by
  choose p hp using hs
  rintro ⟨q,hq⟩
  let z : Fin 4 → ChartMovie.Planes :=
    ![.inl (0,p 0),.inl (1,p 1),.inl (2,p 2),.inr q]
  have hi : Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z]
  apply h.avoids t z hi x
  intro i
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hq

theorem no_four (h : ChartMovie.LocalComparison a L η M) :
    NoFour (60*L) (height L) (retainedFilm M) (addedFilm M) := by
  rintro t _ x ⟨hf,q,_,hq⟩
  exact no_four_world h (clock t) x
    (fun i => image_subset_range _ _ (hf i)) ⟨q,hq⟩

theorem tips_family (hL : 0 < L) (he : widthOK L η) :
    tips L η = (MarkedRound.family hL (ChartMovie.fine he)).patch L 1 := by
  funext i p
  have ht := ChartMovie.retained_after hL he (fun _ => 1) (t := 2) le_rfl i p
  change (MarkedRound.family hL (ChartMovie.fine he)).movie 2 i p = tips L η i p at ht
  rw [Family.movie,show rise L 2 = L by
    simp [rise,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)],
    show turn 2 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)] at ht
  exact ht.symm

theorem tips_inj (hL : 0 < L) (he : widthOK L η) (i) : Injective (tips L η i) := by
  rw [tips_family hL he]
  exact (MarkedRound.family hL (ChartMovie.fine he)).patch_injective (finalActive hL) i

theorem finish_first (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (i) :
    first (complete hL he a) i 2 = tips L η i := by
  funext p
  rw [first,ChartMovie.end_map ha hL he le_rfl]
  rfl

theorem finish_last (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    last (complete hL he a) 2 = bubble a L η := by
  funext p
  rw [last,ChartMovie.end_map ha hL he le_rfl]
  rfl

theorem slice_regular {f : ℝ → Plane → Pt} (hf : ChartMovie.RegularSheet f) (t : ℝ) :
    ContDiff ℝ ∞ (f t) ∧ Injective (f t) ∧ ∀ p, Injective (fderiv ℝ (f t) p) :=
  ⟨hf.smooth.comp (f := fun p => (t,p)) (contDiff_const.prodMk contDiff_id),hf.inj t,hf.rank t⟩

theorem tips_regular (hL : 0 < L) (he : widthOK L η) (i) :
    ContDiff ℝ ∞ (tips L η i) ∧ ∀ p, Injective (fderiv ℝ (tips L η i) p) := by
  have ha : signOK (fun _ => 1) := fun _ => .inr rfl
  rw [← finish_first ha hL he i]
  have hf := ChartMovie.first_regular hL he (fun _ => 1) i
  exact ⟨(slice_regular hf 2).1,hf.rank 2⟩

theorem bubble_regular (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ContDiff ℝ ∞ (bubble a L η) ∧ Injective (bubble a L η) ∧
      ∀ p, Injective (fderiv ℝ (bubble a L η) p) := by
  rw [← finish_last ha hL he]
  have hf := ChartMovie.last_regular hL he ha
  exact slice_regular hf 2

end SphereQ.Relative.Model
end
