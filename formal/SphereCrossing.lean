import SpherePasting
import SmoothSpace
import EventChart

/-!
# A genuine crossing on a closed source sphere

We center a single event in space and time. The transversality input
is stated in terms of the derivatives of the parametrized sphere, not
the existence of coordinate changes, chart codes, or a homotopy.
-/
noncomputable section
open Set Metric Filter Function MarkedDisks ChartMovie ChartMovie.Crossing
open ChartMovie.Pasting
open scoped ContDiff Topology Manifold
namespace SphereQ

variable {F G : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S} {A : World →L[ℝ] Levels}
  {ε : Fin 3 → ℝ} {χ ψ : World → Y} {L η : ℝ} {u : U}

theorem center_zero (x : S) : ctr x = 0 := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  change stereographic' 2 (-x) x = 0
  have he := stereographic_neg_apply x
  simp only [stereographic',OpenPartialHomeomorph.trans_apply]
  rw [he]
  exact map_zero (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-x))).repr

theorem chart_lift (x : S) : Filter.map (param x) (𝓝 (0:P)) = 𝓝 x := by
  rw [← center_zero x]
  exact (chartAt P x).symm_map_nhds_eq (mem_chart_source P x)

@[simp] theorem at_center (x : S) : param x 0 = x := by
  rw [← center_zero x, param_center]

theorem regular_origin (h : Regular F) : RegularAtZero F := by
  intro x
  have hc := h.chart 0 x
  change ContDiffAt ℝ ∞ (onPatch F (param x)) (0,ctr x) ∧
    Injective (fderiv ℝ (F 0 ∘ param x) (ctr x)) at hc
  rw [center_zero x] at hc
  exact ⟨0,param x,at_center x,chart_lift x,hc⟩

/-- Shift the event to (0,0) without changing the rank or fibers. -/
def based (F : Movie) (t : ℝ) (y : Y) : Movie := fun s x => F (t+s) x - y

theorem Regular.retime (h : Regular F) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Regular (fun t => F (φ t)) := ⟨h.1.retime hφ,fun _ => h.2 _⟩

theorem Regular.post (h : Regular F) {v : ℝ → Y → Y}
    (hv : ContDiff ℝ ∞ (uncurry v)) (hi : ∀ t x, Injective (fderiv ℝ (v t) x)) :
    Regular (fun t x => v t (F t x)) := by
  apply regular_of_charts
  intro t x
  have hc := h.chart t x
  have hv' := hv.contDiffAt (x:=(t,F t (param x (ctr x))))
  exact rechart_at h hc.1 hc.2 hv' (hi _ _)
  where
    rechart_at {t : ℝ} {x : S} (_h : Regular F)
        (hs : ContDiffAt ℝ ∞ (fun w : ℝ × P => F w.1 (param x w.2)) (t,ctr x))
        (hd : Injective (fderiv ℝ (F t ∘ param x) (ctr x)))
        (hZ : ContDiffAt ℝ ∞ (uncurry v) (t,F t (param x (ctr x))))
        (hI : Injective (fderiv ℝ (v t) (F t (param x (ctr x))))) :
        ContDiffAt ℝ ∞ (fun w : ℝ × P => v w.1 (F w.1 (param x w.2))) (t,ctr x) ∧
        Injective (fderiv ℝ (v t ∘ F t ∘ param x) (ctr x)) := by
      have hk : ContDiffAt ℝ ∞ (v t) (F t (param x (ctr x))) :=
        hZ.comp _ (f:=fun q => (t,q)) (contDiffAt_const.prodMk contDiffAt_id)
      have hj : ContDiffAt ℝ ∞ (F t ∘ param x) (ctr x) :=
        hs.comp _ (f:=fun q => (t,q)) (contDiffAt_const.prodMk contDiffAt_id)
      refine ⟨hZ.comp (t,ctr x) (f:=fun w : ℝ × P => (w.1,F w.1 (param x w.2)))
        (contDiffAt_fst.prodMk hs),?_⟩
      rw [fderiv_comp (f:=F t ∘ param x) (ctr x) (hk.differentiableAt (by simp)) (hj.differentiableAt (by simp))]
      exact hI.comp hd

theorem Regular.based (h : Regular F) (t : ℝ) (y : Y) : Regular (SphereQ.based F t y) := by
  have h' := h.retime (φ := fun s => t+s) (contDiff_const.add contDiff_id)
  apply h'.post (v:=fun _ z => z - y) (contDiff_snd.sub contDiff_const)
  intro a x
  change Injective (fderiv ℝ (fun z => id z - y) x)
  rw [(hasFDerivAt_id (𝕜:=ℝ) x).sub_const y |>.fderiv]
  exact Function.injective_id

theorem ambient_family (h : Regular F) (ha : Ambient χ ψ)
    {φ : ℝ → ℝ} (ht : ContDiff ℝ ∞ φ) :
    Regular (fun t x => χ (φ t,F t x)) :=
  h.post (v:=fun t y => χ (φ t,y))
    (ha.smooth.comp (f:=fun w : ℝ × Y => (φ w.1,w.2))
      ((ht.comp contDiff_fst).prodMk contDiff_snd))
    (fun _ _ => ha.rank _ _)

/-- Four actual preimages at the event, with independent spacetime
normal rows. Spatial independence is imposed for each triple. The time
slice is required to have no second quadruple value. -/
structure Ordinary (F : Movie) (t : ℝ) (y : Y) (p : Fin 4 → S)
    (A : World →L[ℝ] Levels) : Prop where
  distinct : Injective p
  value : ∀ i, F t (p i) = y
  full : ∀ x, F t x = y → ∃ i, x = p i
  other : ∀ y', y' ≠ y → NoFourAt (F t) y'
  normal : ∀ i v,
    A (fderiv ℝ (traceMap (onPatch (based F t y) (param (p i)))) 0 v) i = 0
  independent : Injective A
  triples : SpatialTriples A

theorem Ordinary.source (ho : Ordinary F t y p A) (h : Regular F) :
    SourceEvent (based F t y) (fun i => param (p i)) A := by
  have hb := h.based t y
  refine ⟨hb.1.cont,fun i => by rw [at_center]; exact chart_lift _,?_,?_,?_,ho.normal,ho.independent,ho.triples⟩
  · simpa only [at_center] using ho.distinct
  · intro x hx
    change F (t+0) x - y = 0 at hx
    rw [add_zero,sub_eq_zero] at hx
    simpa only [at_center] using ho.full x hx
  · intro i
    refine ⟨?_,Eventually.of_forall fun z =>
      (spatial_smooth hb.1 (p i)).contDiffAt,?_⟩
    · change F (t+0) (param (p i) 0) - y = 0
      rw [add_zero,at_center,ho.value,sub_self]
    · have hi : Injective (fderiv ℝ (based F t y 0 ∘ param (p i)) (ctr (p i))) :=
        (hb.chart 0 (p i)).2
      rw [center_zero] at hi
      exact hi

theorem Ordinary.alone (ho : Ordinary F t y p A) :
    ∀ X, X ≠ 0 → NoFourAt (based F t y 0) X := by
  intro X hn xs hi hx
  apply ho.other (X+y) (by simpa) xs hi
  intro i
  have h := hx i
  rw [based,add_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem Ordinary.model (ho : Ordinary F t y p A) (h : Regular F) (hε : signOK ε) :
    Nonempty (Model (based F t y) (fun i => param (p i)) A ε) :=
  (ho.source h).model (regular_origin (h.based t y)) ho.alone hε

theorem Regular.straight (h : Regular F) (ha : Ambient χ ψ) (L : ℝ) :
    Regular (straighten F χ L) :=
  ambient_family (h.retime (time_smooth L)) ha (time_smooth L)

abbrev window (L : ℝ) := 20*L*Real.sqrt 3

theorem left_clock (L : ℝ) : eventTime L (-2) = -window L := by
  simp [eventTime,rimQ,bypassTime,window,Real.smoothTransition.zero]
theorem right_clock (L : ℝ) : eventTime L 2 = window L := by
  rw [eventTime,rim_end (Real.smoothTransition.one_of_one_le
    (by norm_num : 1 ≤ (2:ℝ)+2))]

/-- Arc crossing an arbitrary open subset of space. The coordinate
change may be large far from the event. Pulling the replaced family
back at every time cancels that change outside the actual support. -/
abbrev EventModel (F : Movie) (t : ℝ) (y : Y) (p : Fin 4 → S)
    (A : World →L[ℝ] Levels) (ε : Fin 3 → ℝ) :=
  Model (based F t y) (fun i => param (p i)) A ε

def restore (M : EventModel F t y p A ε) (L : ℝ) (G : Movie) : Movie :=
  fun s x => y + M.ψ (eventTime L s,G s x)

def endpoint (M : EventModel F t y p A ε) (L η : ℝ) : Map :=
  fun x => y + M.ψ (window L,insertAt (M.movie L) (M.coding L) L η M.a x)

theorem restored_regular (M : EventModel F t y p A ε) (L : ℝ)
    (hg : Regular G) : Regular (restore M L G) := by
  have hs := ambient_family hg M.ambient.symm (time_smooth L)
  apply hs.post (v:=fun _ z => y+z) (contDiff_const.add contDiff_snd)
  intro a x
  change Injective (fderiv ℝ (fun z => y + id z) x)
  rw [((hasFDerivAt_id (𝕜:=ℝ) x).const_add y).fderiv]
  exact Function.injective_id

theorem restored_free (M : EventModel F t y p A ε) {s : ℝ} (L : ℝ)
    (hg : Free (G s)) : Free (restore M L G s) := by
  rintro X z ⟨hi,heq⟩
  apply hg (G s (z 0)) z
  refine ⟨hi,fun i => ?_⟩
  exact (M.ambient.symm.bijective (eventTime L s)).1
    (add_left_cancel ((heq i).trans (heq 0).symm))

theorem restore_old (M : EventModel F t y p A ε) (s L : ℝ) (x : S) :
    restore M L (M.movie L) s x = F (t+eventTime L s) x := by
  unfold restore Model.movie straighten based
  rw [M.ambient.left]
  abel

theorem restore_window (M : EventModel F t y p A ε) (hu : IsOpen u) (hy : y ∈ u) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ s X, normSq X ≤ (60*L)^2 → y + M.ψ (eventTime L s,X) ∈ u := by
  have hz : M.ψ 0 = 0 := by
    have h0 := M.ambient.left 0 0
    rw [Prod.mk_zero_zero,M.normal.zero,Prod.mk_zero_zero] at h0
    exact h0
  have hs : Continuous (fun w => y + M.ψ w) :=
    continuous_const.add M.ambient.inv_smooth.continuous
  exact cylinder (P:=fun w => y + M.ψ w ∈ u)
    ((hs.continuousAt (x:=0)).preimage_mem_nhds (hu.mem_nhds (by simpa [hz])))

theorem shorter (h : Regular F) (M : EventModel F t y p A ε) (L : ℝ) :
    Regular (M.movie L) := (h.based t y).straight M.ambient L

/-- All times before and after the event have no quadruple, upon
shrinking the interval. This excludes events escaping to a repeated
point on the source. -/
theorem Ordinary.at_other_times (ho : Ordinary F t y p A) (h : Regular F) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → Free (F (t+s)) := by
  have hu := (ho.source h).unique (regular_origin (h.based t y)) ho.alone
  filter_upwards [hu] with s hs
  rintro hne X q ⟨hi,hq⟩
  have bad : ¬NoFourAt (based F t y s) (X-y) := by
    intro hn
    apply hn q hi
    intro i
    rw [based,hq]
  exact hne (hs _ bad).1

/-- The straightened family is replaced and pulled back by the inverse
ambient change. It is thus a regular homotopy with exactly the original
parametrized map away from the moving chart. -/
def detour (M : EventModel F t y p A ε) (hL : 0 < L) (he : widthOK L η) : Movie :=
  restore M L (replace (M.movie L) (M.coding L) hL he M.a)

theorem detour_properties (h : Regular F) (M : EventModel F t y p A ε)
    (hu : IsOpen u) (hy : y ∈ u) (hf : ∀ s x, F s x ∈ u) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ (hL : 0 < L) (η : ℝ) (he : widthOK L η),
    Allowed u (detour M hL he) ∧
    detour M hL he (-2) = F (t-window L) ∧
    detour M hL he 2 = endpoint M L η ∧
    ∀ s x, (21*L)^2 < normSq (M.movie L s x) →
      detour M hL he s x = F (t+eventTime L s) x := by
  filter_upwards [M.chart, restore_window M hu hy] with L hM hU
  intro hL η he
  let J := replace (M.movie L) (M.coding L) hL he M.a
  have hJ : Allowed univ J := replacement_allowed hM.1 (shorter h M L) hM.2
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hL he M.signs_ok
  have hv := local_comparison hL he M.signs_ok
  have hr := restored_regular M L hJ.regular
  have same (s x) (hx : J s x = M.movie L s x) :
      detour M hL he s x = F (t+eventTime L s) x := by
    change y + M.ψ (eventTime L s,J s x) = _
    rw [hx]
    exact restore_old M _ _ _
  refine ⟨⟨hr.1,fun s => ⟨hr.2 s,restored_free M L (hJ.good s).free,?_⟩⟩,?_,?_,?_⟩
  · intro x
    by_cases hx : J s x = M.movie L s x
    · rw [same s x hx]
      exact hf _ _
    · have hb := (changed (hM.1.iso s) hv x hx).2
      obtain ⟨X,hX,hx'⟩ := hb
      change X = J s x at hx'
      rw [hx'] at hX
      exact hU s (J s x) (hX.trans (by nlinarith [sq_nonneg L]))
  · funext x
    rw [same (-2) x (congrFun (pre_event hM.1 hv le_rfl) x),left_clock,sub_eq_add_neg]
  · funext x
    unfold detour restore replace substitute endpoint insertAt
    rw [right_clock,end_map M.signs_ok hL he le_rfl]
  · exact fun s x hx => same s x (fixed_at hM.1 hv x hx)

/-- Local result in the original open target. The endpoint is defined
explicitly by the three retained tip profiles and the fourth stem in the
constructed chart. The code is produced, not hypothesized. -/
theorem cross (h : Regular F) (ho : Ordinary F t y p A) (hε : signOK ε)
    (hu : IsOpen u) (hf : ∀ s x, F s x ∈ u) :
    ∃ M : EventModel F t y p A ε, ∀ᶠ L in 𝓝[>] (0:ℝ), 0 < L ∧
      Good u (F (t+window L)) ∧
      ∀ η, widthOK L η → Joined u (F (t-window L)) (endpoint M L η) ∧
        Good u (endpoint M L η) := by
  obtain ⟨M⟩ := ho.model h hε
  refine ⟨M,?_⟩
  have hy : y ∈ u := ho.value 0 ▸ hf t (p 0)
  have ht : Tendsto window (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous window := (continuous_const.mul continuous_id).mul continuous_const
    simpa [window] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,detour_properties h M hu hy hf,
    ht.eventually (ho.at_other_times h)] with L hL hD hplus
  change 0 < L at hL
  refine ⟨hL,⟨h.2 _,hplus (by unfold window; positivity),hf _⟩,?_⟩
  intro η he
  obtain ⟨hd,h0,h1,_⟩ := hD hL η he
  rw [← h0,← h1]
  exact ⟨Joined.of_times hd _ _,hd.good _⟩

end SphereQ
end
#print axioms SphereQ.Ordinary.model
#print axioms SphereQ.detour_properties
#print axioms SphereQ.cross
