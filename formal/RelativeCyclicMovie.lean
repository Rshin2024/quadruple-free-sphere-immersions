import RelativeBubble

/-!
# Cyclic reassignment by an ambient isotopy with the same rim clock

The original movie is accelerated only after its last height change
and after the full rise of the retained pole. The extra time interval
is used for the diagonal turn. All four source maps are composed with
a common ambient diffeomorphism.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK first last complete)
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Cycle
open Model (clock height retainedFilm addedFilm initial tips bubble)

def pace (t : ℝ) := t + clip (t-1)
def quick (M : ChartMovie.Event) : ChartMovie.Event := fun t => M (pace t)
def amount (b : Bool) (t : ℝ) := sense b * clip (pace (clock t)-2)
def vary (b : Bool) (L : ℝ) (G : Params → Pt) (z : Params) := move L (amount b z.2) (G z)
def firstFilm (M : ChartMovie.Event) (b : Bool) (L : ℝ) : TripleFilm :=
  fun i => vary b L (retainedFilm (quick M) i)
def lastFilm (M : ChartMovie.Event) (b : Bool) (L : ℝ) :=
  vary b L (addedFilm (quick M))

theorem pace_smooth : ContDiff ℝ ∞ pace :=
  contDiff_id.add (clip_smooth.comp (contDiff_id.sub contDiff_const))

theorem amount_smooth (b : Bool) : ContDiff ℝ ∞ (amount b) := by
  have hc : ContDiff ℝ ∞ clock := by unfold clock; fun_prop
  exact contDiff_const.mul (clip_smooth.comp ((pace_smooth.comp hc).sub contDiff_const))

theorem pace_start {t : ℝ} (ht : t ≤ 1) : pace t = t := by
  rw [pace,clip_zero (by linarith : t-1 ≤ 0),add_zero]

theorem pace_finish {t : ℝ} (ht : 2 ≤ t) : pace t = t+1 := by
  rw [pace,clip_one (by linarith : 1 ≤ t-1)]

theorem amount_start (b : Bool) : amount b 0 = 0 := by
  rw [amount,Model.clock_zero,pace_start (by norm_num : (-2:ℝ) ≤ 1),
    clip_zero (by norm_num : (-2:ℝ)-2 ≤ 0),mul_zero]

theorem amount_finish (b : Bool) : amount b 1 = sense b := by
  rw [amount,Model.clock_one,pace_finish le_rfl,clip_one (by norm_num : (1:ℝ) ≤ 2+1-2),mul_one]

theorem pace_values (L t : ℝ) :
    rise L (pace t) = rise L t ∧ ChartMovie.rimQ L (pace t) = ChartMovie.rimQ L t := by
  rcases le_or_gt t 1 with ht|ht
  · rw [pace_start ht]; exact ⟨rfl,rfl⟩
  have hp : 1 < pace t := ht.trans_le (le_add_of_nonneg_right (clip_mem _).1)
  rw [rise,rise,Real.smoothTransition.one_of_one_le hp.le,Real.smoothTransition.one_of_one_le ht.le,
    ChartMovie.rimQ,ChartMovie.rimQ,ChartMovie.bypassTime,ChartMovie.bypassTime,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ pace t+2),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+2)]
  exact ⟨rfl,rfl⟩

theorem pace_regular {g : ℝ → Plane → Pt} (h : ChartMovie.RegularSheet g) :
    ChartMovie.RegularSheet (g ∘ pace) :=
  ⟨h.smooth.comp ((pace_smooth.comp contDiff_fst).prodMk contDiff_snd),
    fun t => h.inj (pace t),fun t => h.rank (pace t)⟩

variable {L η : ℝ} {a : Fin 3 → ℝ} {M : ChartMovie.Event}

theorem quick_comparison (h : ChartMovie.LocalComparison a L η M) :
    ChartMovie.LocalComparison a L η (quick M) := by
  have hbase (t : ℝ) : ChartMovie.baseline a L (pace t) = ChartMovie.baseline a L t := by
    funext x
    rcases x with ⟨i,p⟩|p
    · rfl
    rw [ChartMovie.baseline,ChartMovie.baseline,ChartMovie.standard,ChartMovie.standard,
      (pace_values L t).2]
  refine ⟨fun i => pace_regular (h.retained i),pace_regular h.added,?_,?_,
    fun t => h.collar₃ (pace t),?_,?_,?_,fun t => h.avoids (pace t),?_⟩
  · intro t ht
    rw [quick,pace_start (by linarith : t ≤ 1),h.start t ht]
  · intro t ht
    exact h.finish _ (by rw [pace_finish ht];linarith)
  · intro t p hp
    exact (h.collar₄ (pace t) p hp).trans (congrFun (hbase t) (.inr p))
  · intro t x hx
    rw [← hbase] at hx ⊢
    exact h.support _ x hx
  · intro t i
    rw [← (pace_values L t).1]
    exact h.marked (pace t) i
  intro t ht
  exact h.count _ (by rw [pace_finish ht];linarith)

private theorem vary_general {A : ℝ → Pt → Pt} (hA : ContDiff ℝ ∞ (uncurry A))
    (hm : ∀ t x, A t x ∈ sphereBall (60*L) ↔ x ∈ sphereBall (60*L))
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) {G : Params → Pt} {u : ℝ → ℝ}
    (hg : Proper (60*L) u G) :
    Proper (60*L) u (fun z => A (α z.2) (G z)) :=
  ⟨hA.comp_contDiffOn ((hα.comp contDiff_snd).contDiffOn.prodMk hg.smooth),
    hA.continuous.comp_continuousOn
      ((hα.continuous.comp continuous_snd).continuousOn.prodMk hg.continuous),
    fun z hz ht => (hm _ _).mpr (hg.inside z hz ht)⟩

theorem vary_proper (hL : 0 < L) (b : Bool) {G : Params → Pt} {u : ℝ → ℝ}
    (hg : Proper (60*L) u G) : Proper (60*L) u (vary b L G) :=
  vary_general (A := move L) (move_smooth L) (moved_ball hL) (amount_smooth b) hg

theorem prescribed (ha : signOK a) (hL : 0 < L) (h : ChartMovie.LocalComparison a L η M)
    (b : Bool) : Prescribed (60*L) a (height L) (firstFilm M b L) (lastFilm M b L) := by
  have H := Model.prescribed ha hL (quick_comparison h)
  refine ⟨ha,H.height,fun i => vary_proper hL b (H.first i),vary_proper hL b H.last,?_,?_⟩
  · intro i z hz
    rw [firstFilm,vary,H.fixed i z hz]
    apply fixed_at_rim hL
    rw [normSq_original]
    simpa using (edge.mp hz).2
  intro z hz
  rw [lastFilm,vary,H.moving z hz]
  apply fixed_at_rim hL
  rw [flat_sq ha,(edge.mp hz).2]

theorem no_four (h : ChartMovie.LocalComparison a L η M) (b : Bool) :
    NoFour (60*L) (height L) (firstFilm M b L) (lastFilm M b L) := by
  rintro t ht x ⟨hp,q,hq,rfl⟩
  apply Model.no_four (quick_comparison h) t ht (slice (addedFilm (quick M)) t q)
  refine ⟨?_,q,hq,rfl⟩
  intro i
  obtain ⟨p,hp',he⟩ := hp i
  exact ⟨p,hp',move_inj L (amount b t) he⟩

private theorem regular_general {A : ℝ → Pt → Pt} (hA : ContDiff ℝ ∞ (uncurry A))
    (hd : ∀ t, ContDiff ℝ ∞ (A t)) (hi : ∀ t, Injective (A t))
    (hr : ∀ t x, Injective (fderiv ℝ (A t) x))
    {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    {f : ℝ → Plane → Pt} (h : ChartMovie.RegularSheet f) :
    ChartMovie.RegularSheet (fun t => A (α t) ∘ f (β t)) := by
  refine ⟨hA.comp ((hα.comp contDiff_fst).prodMk
    (h.smooth.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd))),
    fun t => (hi _).comp (h.inj _),?_⟩
  intro t p
  have hf := (Model.slice_regular h (β t)).1.differentiable (by simp) p
  rw [fderiv_comp _ ((hd _).differentiable (by simp) _) hf]
  exact (hr _ _).comp (h.rank _ _)

theorem regular {f : ℝ → Plane → Pt} (h : ChartMovie.RegularSheet f)
    (b : Bool) (L : ℝ) :
    ChartMovie.RegularSheet (fun t => move L (amount b t) ∘ f (clock t)) :=
  regular_general (A := move L) (move_smooth L) (move_slice L) (move_inj L) (move_rank L)
    (amount_smooth b) (β := clock) (by unfold clock; fun_prop) h

theorem ordinary_regular (h : ChartMovie.LocalComparison a L η M) (b : Bool) (i : Fin 3) :
    ChartMovie.RegularSheet (fun t => sheets (firstFilm M b L) t i) :=
  regular ((quick_comparison h).retained i) b L

theorem fourth_regular (h : ChartMovie.LocalComparison a L η M) (b : Bool) :
    ChartMovie.RegularSheet (slice (lastFilm M b L)) :=
  regular (quick_comparison h).added b L

theorem start (h : ChartMovie.LocalComparison a L η M) (b : Bool) :
    sheets (firstFilm M b L) 0 = original ∧ slice (lastFilm M b L) 0 = initial a L := by
  constructor
  · funext i p
    change move L (amount b 0) (sheets (retainedFilm (quick M)) 0 i p) = _
    rw [amount_start,move_zero,Model.retained_start (quick_comparison h)]
  funext p
  change move L (amount b 0) (slice (addedFilm (quick M)) 0 p) = _
  rw [amount_start,move_zero,Model.added_start (quick_comparison h)]

theorem finish (h : ChartMovie.LocalComparison a L η M) (b : Bool) :
    sheets (firstFilm M b L) 1 = assigned L η b ∧
      slice (lastFilm M b L) 1 = move L (sense b) ∘ bubble a L η := by
  constructor
  · funext i p
    change move L (amount b 1) (sheets (retainedFilm (quick M)) 1 i p) = _
    rw [amount_finish,Model.retained_finish (quick_comparison h)]
    rfl
  funext p
  change move L (amount b 1) (slice (addedFilm (quick M)) 1 p) = _
  rw [amount_finish,Model.added_finish (quick_comparison h)]
  rfl

end SphereQ.Relative.Cycle
end
