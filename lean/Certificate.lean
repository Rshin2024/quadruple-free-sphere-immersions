import Glued

/-!
# Local comparison on four fixed parameter planes

The single entry point is ChartMovie.local_comparison. It takes a positive
length, a sufficiently small positive common width, and three signs.
The domain is a disjoint sum of four copies of R². All image comparisons
use actual source points. The first three charts are indexed by Fin 3
and the fourth by the right summand. Distances in R³ use normSq.
-/
noncomputable section
open Set Filter Metric MarkedBend MarkedDisks
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie
variable {L η : ℝ} {a : Fin 3 → ℝ}

abbrev Pt := FixedFoot.Point
abbrev Planes := Source Plane
abbrev Event := ℝ → Planes → Pt

def coordMap : E →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := FourDisk.coords
    map_add' := by intro x y; simp [FourDisk.coords]
    map_smul' := by intro c x; simp [FourDisk.coords] }

abbrev first (F : Event) (i : Fin 3) (t : ℝ) (p : Plane) := F t (.inl (i,p))
abbrev last (F : Event) (t : ℝ) (p : Plane) := F t (.inr p)

structure RegularSheet (f : ℝ → Plane → Pt) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2)
  inj : ∀ t, Function.Injective (f t)
  rank : ∀ t p, Function.Injective (fderiv ℝ (f t) p)

theorem RegularSheet.disk {f : ℝ → Plane → Pt} (h : RegularSheet f)
    (t : ℝ) (c : Plane) (r : ℝ) :
    Topology.IsClosedEmbedding (fun p : ↥(closedBall c r) => f t p.val) := by
  have hs := h.smooth.continuous.comp
    (show Continuous (fun p : Plane => (t,p)) from continuous_const.prodMk continuous_id)
  exact (continuousOn_iff_continuous_domRestrict.mp
    (hs.continuousOn (s:=closedBall c r))).isClosedEmbedding
    (injOn_iff_injective.mp (h.inj t).injOn)

theorem first_regular (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (i : Fin 3) :
    RegularSheet (first (complete hL he a) i) := by
  let D := MarkedRound.family hL (fine he)
  exact ⟨D.movie_smooth i,fun t => D.patch_injective (clock_active hL t) i,
    fun t => D.full_rank (clock_active hL t) i⟩

theorem last_regular (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    RegularSheet (last (complete hL he a)) := by
  refine ⟨coordMap.contDiff.comp (entire_smooth ha hL he),
    fun t => FourDisk.coords_injective.comp (entire_injective ha hL he t),?_⟩
  intro t p
  have ht := (entire_smooth ha hL he).comp
    (show ContDiff ℝ ∞ (fun p : Plane => (t,p)) from contDiff_const.prodMk contDiff_id)
  change ContDiff ℝ ∞ (fourthStage a L η t) at ht
  change Function.Injective (fderiv ℝ (⇑coordMap ∘ fourthStage a L η t) p)
  rw [fderiv_comp p coordMap.differentiableAt (ht.differentiable (by simp) _),coordMap.fderiv]
  exact FourDisk.coords_injective.comp (entire_rank ha hL he t p)

def baseline (a : Fin 3 → ℝ) (L : ℝ) (t : ℝ) : Planes → Pt
  | .inl (i,p) => original i p
  | .inr p => FourDisk.coords (standard a L t p)

def target (a : Fin 3 → ℝ) (L η : ℝ) : Planes → Pt
  | .inl (i,p) => disk i L (MarkedRound.model (L/100) η (L/10) L) p
  | .inr p => FourDisk.coords (MarkedRound.fourthMap a (MarkedFrame.frame a L 1) L L η p)

theorem start_map (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    {t : ℝ} (ht : t ≤ -2) :
    complete hL he a t = baseline a L t := by
  funext x
  rcases x with ⟨i,p⟩|p
  · exact retained_before hL he a (by linarith) i p
  change FourDisk.coords (fourthStage a L η t p) = FourDisk.coords (standard a L t p)
  rw [fourth_before ha L η ht,standard,rimQ,show bypassTime t = 0 from
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem end_map (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    {t : ℝ} (ht : 2 ≤ t) : complete hL he a t = target a L η := by
  funext x
  rcases x with ⟨i,p⟩|p
  · exact retained_after hL he a ht i p
  · exact congrArg FourDisk.coords (congrFun (fourth_after ha L η (by linarith : 1 ≤ t)) p)

theorem compact_change (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (t : ℝ) (x : Planes) (h : complete hL he a t x ≠ baseline a L t x) :
    normSq (baseline a L t x) ≤ (21*L)^2 ∧
    normSq (complete hL he a t x) ≤ (21*L)^2 := by
  let D := MarkedRound.family hL (fine he)
  rcases x with ⟨i,p⟩|p
  · obtain ⟨hp,hx⟩ := D.support (clock_active hL t) i p h
    change normSq (original i p) ≤ _ ∧ normSq (D.patch (rise L t) (turn t) i p) ≤ _
    rw [normSq_original]
    constructor
    · exact (sq_le_sq₀ (norm_nonneg p) (by positivity)).mpr (by linarith)
    · exact hx.le.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith))
  · have hm := fourth_support ha hL he t p (fun e => h (congrArg FourDisk.coords e))
    change normSq (FourDisk.coords (standard a L t p)) ≤ _ ∧
      normSq (FourDisk.coords (fourthStage a L η t p)) ≤ _
    rw [FourDisk.sq_formula,FourDisk.sq_formula]
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hm.2.2,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hm.2.1⟩

/-- All pasting, endpoint and multiplicity conclusions refer to one
parametrized movie F. The exterior of each chart is left in the original
time-dependent plane. No genericity of intermediate times is asserted. -/
structure LocalComparison (a : Fin 3 → ℝ) (L η : ℝ) (F : Event) : Prop where
  retained : ∀ i, RegularSheet (first F i)
  added : RegularSheet (last F)
  start : ∀ t ≤ -2, F t = baseline a L t
  finish : ∀ t ≥ 2, F t = target a L η
  collar₃ : ∀ t i p, 7*L/4 ≤ ‖p‖ → first F i t p = original i p
  collar₄ : ∀ t p, L/2 + 2*η ≤ ‖p‖ → last F t p = FourDisk.coords (standard a L t p)
  support : ∀ t x, F t x ≠ baseline a L t x →
    normSq (baseline a L t x) ≤ (21*L)^2 ∧ normSq (F t x) ≤ (21*L)^2
  marked : ∀ t i, first F i t (center (rise L t)) = pole (rise L t) ∧
    ∀ v, fderiv ℝ (first F i t) (center (rise L t)) v = original i v
  avoids : ∀ t (pts : Fin 4 → Planes), Function.Injective pts →
    ∀ X, ¬ ∀ i, F t (pts i) = X
  count : ∀ t ≥ 2, {X | normSq (X - pole L) ≤ (L/3)^2 ∧
      MarkedRound.ThreeAt (F t) X}.ncard = 8

theorem local_comparison (hL : 0 < L) (he : η ∈ Ioc (0:ℝ) (L/1000000))
    (ha : ∀ i, a i = -1 ∨ a i = 1) :
    LocalComparison a L η (complete hL he a) := by
  let D := MarkedRound.family hL (fine he)
  exact {
    retained := first_regular hL he a
    added := last_regular hL he ha
    start := fun _ ht => start_map ha hL he ht
    finish := fun _ ht => end_map ha hL he ht
    collar₃ := fun t i _ hp => retained_outer D t i hp
    collar₄ := fun t _ hp => congrArg FourDisk.coords (fourth_outer ha hL he t hp)
    support := compact_change ha hL he
    marked := fun t i => D.marked (clock_active hL t) i
    avoids := no_four ha hL he
    count := fun _ ht => eight ha hL he ht }

/-- An explicit admissible width exists for every length and sign choice. -/
theorem exists_comparison (hL : 0 < L) (ha : ∀ i, a i = -1 ∨ a i = 1) :
    ∃ η ∈ Ioo (0:ℝ) (L/1000000), ∃ F : Event, LocalComparison a L η F := by
  have he : L/2000000 ∈ Ioo (0:ℝ) (L/1000000) := ⟨by positivity,by linarith⟩
  exact ⟨_,he,_,local_comparison hL ⟨he.1,he.2.le⟩ ha⟩

end ChartMovie
end
#print axioms ChartMovie.RegularSheet.disk
#print axioms ChartMovie.local_comparison
#print axioms ChartMovie.exists_comparison
