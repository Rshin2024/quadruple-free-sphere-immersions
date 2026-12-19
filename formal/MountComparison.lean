import MountLocal

/-!
# The comparison in the connected mounted family

The original and auxiliary charts have identical ordered normal
equations in experiment coordinates. The new coding is computed from
the old sphere source. The replacement is restored to physical space,
where it stays inside the allowed target and agrees with the original
map away from its support.
-/

noncomputable section
namespace Mount.Window
open Filter Topology Set MarkedDisks ChartMovie.Pasting
open ChartMovie.Crossing (World Ambient Fibres Patches UniqueEvent Covered straighten
  codes eventTime time_smooth)
open SphereQ (S U Map Movie Regular Allowed)
open TestSpheres (Pt Param Ready AuxiliaryChart eventOrder)
open scoped ContDiff

variable {f : Map} {x : S} {u : U} (W : Window f x u)
  {n : ℕ} {γ : ℝ → Param} {X : Pt} {g : Fin n → Fin 5} {l : Fin 4 → Fin n}
  {k : Fin 4} {b : Signs} {L η : ℝ}
  (M : AuxiliaryChart g (b ∘ g) l k γ X)

def orderedMovie (L : ℝ) := straighten (W.localMovie n γ b X) M.χ L
def coding (L : ℝ) :=
  codes (W.orderedMovie M L) (W.patchSet (g ∘ eventOrder l k) ∘ M.q) M.a L

theorem coverage (hf : SphereQ.Imm f) (hg : Index n g) (hl : Function.Injective l)
    (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g (eventOrder l k) γ X)
    (hu : UniqueEvent (W.localMovie n γ b X)) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), Covered (W.orderedMovie M L)
      (W.patchSet (g ∘ eventOrder l k) ∘ M.q) M.a L := by
  have ht := W.local_fibres hg hp hx ho b
  have hpatch := W.patches hf (hg.inj.comp (hl.comp (TestSpheres.reorder k).injective))
  have hs := (W.local_regular hf hc hp n b X).1.cont
  have hε : ChartMovie.signOK (TestSpheres.retainedSigns (TestSpheres.faceSigns (b ∘ g) l k) ∘ M.p) :=
    fun _ => TestSpheres.orientation_sign _
  have hfib : ∀ᶠ w in 𝓝 0, Fibres (W.localMovie n γ b X)
      (W.patchSet (g ∘ eventOrder l k) ∘ M.q) w
      (fun j => TestSpheres.eventLevels g (b ∘ g) l k γ X w (M.q j) = 0) :=
    ht.mono fun _ hw => hw.relabel M.q
  exact ChartMovie.Crossing.uniform_coverage hs hu M.ambient hε M.normal
    (hpatch.relabel M.q) hfib

def restore (L : ℝ) (F : Movie) : Movie :=
  fun t y => W.world (X + M.ψ (eventTime L t,F t y))

def bypass (hL : 0 < L) (he : ChartMovie.widthOK L η) : Movie :=
  W.restore M L (SphereQ.replace (W.orderedMovie M L) (W.coding M L) hL he M.a)

def insertion (L η : ℝ) : Map :=
  fun y => W.world (X + M.ψ (SphereQ.window L,
    SphereQ.insertAt (W.orderedMovie M L) (W.coding M L) L η M.a y))

theorem restore_regular {F : Movie} (h : Regular F) (L : ℝ) : Regular (W.restore M L F) := by
  have h0 := SphereQ.ambient_family h M.ambient.symm (time_smooth L)
  have h1 : Regular (fun t y => X + M.ψ (eventTime L t,F t y)) := by
    apply h0.post (v := fun _ Z => X + Z) (contDiff_const.add contDiff_snd)
    intro t Z
    change Function.Injective (fderiv ℝ (fun Y => X + id Y) Z)
    rw [((hasFDerivAt_id (𝕜 := ℝ) Z).const_add X).fderiv]
    exact Function.injective_id
  exact h1.post (v := fun _ Z => W.world Z) (W.world_chart.smooth.comp contDiff_snd)
    (fun _ => W.world_chart.rank)

theorem restore_free {F : Movie} (L t : ℝ) (h : SphereQ.Free (F t)) :
    SphereQ.Free (W.restore M L F t) := by
  rintro Y a ⟨ha,he⟩
  apply h (F t (a 0)) a
  exact ⟨ha,fun j => (M.ambient.symm.bijective (eventTime L t)).1
    (add_left_cancel (W.world_chart.inj ((he j).trans (he 0).symm)))⟩

theorem restore_old (L t : ℝ) (y : S) :
    W.restore M L (W.orderedMovie M L) t y = W.run 0 n γ b (eventTime L t) y := by
  unfold restore orderedMovie straighten localMovie
  rw [M.ambient.left,add_sub_cancel,W.world_local]

theorem restored_window (hx : study X) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ t Y, normSq Y ≤ (60*L)^2 → W.world (X+M.ψ (eventTime L t,Y)) ∈ u := by
  have hz : M.ψ 0 = 0 := by
    have h := M.ambient.left 0 0
    rw [Prod.mk_zero_zero,M.normal.zero,Prod.mk_zero_zero] at h
    exact h
  have hc : Continuous (fun w => X+M.ψ w) := continuous_const.add M.ambient.inv_smooth.continuous
  have ht : Tendsto (fun w => X+M.ψ w) (𝓝 0) (𝓝 X) := by simpa [hz] using hc.tendsto 0
  apply ChartMovie.Crossing.cylinder (P := fun w => W.world (X + M.ψ w) ∈ u)
  filter_upwards [ht.eventually (study_open.eventually_mem hx)] with w hw
  exact W.world_inside hw.2.le

def Replaced (L : ℝ) :=
  0 < L ∧ ∀ η, ∀ he : ChartMovie.widthOK L η, ∀ hL : 0 < L,
    Allowed u (W.bypass M hL he) ∧
    W.bypass M hL he (-2) = W.run 0 n γ b (-SphereQ.window L) ∧
    W.bypass M hL he 2 = W.insertion M L η ∧
    ∀ t y, (21*L)^2 < normSq (W.orderedMovie M L t y) →
      W.bypass M hL he t y = W.run 0 n γ b (eventTime L t) y

theorem replaced (hf : SphereQ.Good u f) (hg : Index n g) (hl : Function.Injective l)
    (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g (eventOrder l k) γ X)
    (hu : UniqueEvent (W.localMovie n γ b X)) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced M L := by
  filter_upwards [W.coverage M hf.imm hg hl hc hp hx ho hu,W.restored_window M hx] with L h hv
  refine ⟨h.positive,fun η he hL => ?_⟩
  let G := SphereQ.replace (W.orderedMovie M L) (W.coding M L) hL he M.a
  have hs : Regular (W.orderedMovie M L) := (W.local_regular hf.imm hc hp n b X).straight M.ambient L
  have ha : Allowed univ G := SphereQ.replacement_allowed h.chart hs h.local_labels
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hL he M.signing
  have hr := W.restore_regular M ha.regular L
  have hc' := ChartMovie.local_comparison hL he M.signing
  have same (t : ℝ) (y : S) (hy : G t y = W.orderedMovie M L t y) :
      W.bypass M hL he t y = W.run 0 n γ b (eventTime L t) y := by
    change W.world (X + M.ψ (eventTime L t,G t y)) = _
    rw [hy]
    exact W.restore_old M _ _ _
  refine ⟨⟨hr.1,fun t => ⟨hr.2 t,W.restore_free M L t (ha.good t).free,?_⟩⟩,?_,?_,?_⟩
  · intro y
    by_cases hy : G t y = W.orderedMovie M L t y
    · rw [same t y hy]
      exact W.slice_inside hf (ready_stage (hp _) 0 n) b y
    · obtain ⟨Z,hZ,hZ'⟩ := (ChartMovie.Pasting.changed (h.chart.iso t) hc' y hy).2
      change Z = G t y at hZ'
      rw [hZ'] at hZ
      exact hv t (G t y) (hZ.trans (by nlinarith [sq_nonneg L]))
  · funext y
    rw [same (-2) y (congrFun (pre_event h.chart hc' le_rfl) y),SphereQ.left_clock]
  · funext y
    unfold bypass restore SphereQ.replace substitute insertion SphereQ.insertAt
    rw [SphereQ.right_clock,ChartMovie.end_map M.signing hL he le_rfl]
  · exact fun t y hy => same t y (fixed_at h.chart hc' y hy)

theorem Replaced.joined (h : W.Replaced M L) (he : ChartMovie.widthOK L η) :
    SphereQ.Joined u (W.run 0 n γ b (-SphereQ.window L)) (W.insertion M L η) := by
  obtain ⟨ha,h0,h1,_⟩ := h.2 η he h.1
  rw [← h0,← h1]
  exact SphereQ.Joined.of_times ha _ _

end Mount.Window
