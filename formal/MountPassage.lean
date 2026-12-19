import MountCenter

/-!
# Access from the marked centre in the two mounted tests

In the interior case the segment to the entry ball has a unique
transverse crossing of one actual sheet with the specified source sign.
The original parameter direction and chart scaling are retained.
-/

noncomputable section
namespace Mount.Window
open Filter Topology Set MarkedDisks
open TestSpheres (Pt Param z orientation Ready AuxiliaryChart Scale crossing crossingPt
  nearAxis priorFour priorFive up eventTime fifthResidual)
open SphereQ (S U Map)
open scoped ContDiff

variable {f : Map} {x : S} {u : U} (W : Window f x u) {a X : Pt} {q : Param}
  {r : ℝ} {s : Bool} {i : Fin 5} {k : Fin 4} {b : Signs}

structure WallExit (a : Pt) (q : Param) (b : Signs) (i : Fin 5) (X : Pt) (t : ℝ) : Prop where
  time : 0 < t
  top : X.2.2 + t < 200
  smooth : ContDiff ℝ ∞ (fun w => W.world (up X w))
  inside : ∀ w, 0 ≤ w → X.2.2 + w ≤ 3000 → W.world (up X w) ∈ u
  hit : TestSpheres.residual q (up X t) (z i) = 0
  exterior : ∀ j, j ≠ i → 0 < TestSpheres.residual q (up X t) (z j)
  single : ∃! y, W.slice 0 5 q b y = W.world (up X t)
  sign : ∀ y, W.slice 0 5 q b y = W.world (up X t) →
    W.label y = some i ∧ ∃ p, ‖p‖ < 4 ∧ y = W.source i p ∧
      let A := fderiv ℝ (W.slice 0 5 q b ∘ W.source i) p
      0 < orientation (b i) * TestSpheres.det (W.radial i (up X t)) (A e₁) (A e₂)
  transverse : ∃ m > 0, HasDerivAt (fun w =>
    TestSpheres.residual q (W.localPoint (W.world (up X w))) (z i)) m t
  before : ∀ w, 0 ≤ w → w < t → W.world (up X w) ∉ range (W.slice 0 5 q b)
  after : ∀ w, t < w → X.2.2 + w ≤ 3000 →
    JoinedIn (range (W.slice 0 5 q b))ᶜ a (W.world (up X w))

theorem wall_exit (hf : SphereQ.Imm f) (ha : W.Entry a) (hq : Ready q) (b : Signs)
    (hx : air X) (hi : TestSpheres.residual q X (z i) < 0)
    (ho : ∀ j, j ≠ i → 0 < TestSpheres.residual q X (z j)) :
    ∃ t, W.WallExit a q b i X t := by
  obtain ⟨t,ht,he,hd,_,hl,hh⟩ := TestSpheres.rising_exit hi
  have hu : X.2.2 + t < 200 := by
    by_contra! hn
    exact (TestSpheres.outside_box (abs_lt.mp hq.small_u).2.le hq.small_v.le
      (X := up X t) (.inr (.inl hn)) i).ne' he
  have hext (w : ℝ) (hw : 0 ≤ w) (j : Fin 5) (hj : j ≠ i) :
      0 < TestSpheres.residual q (up X w) (z j) := by
    rcases hw.eq_or_lt with hz|hp
    · subst w; simpa [up] using ho j hj
    exact TestSpheres.exterior_above hx.1.2 (TestSpheres.z_bounds j).1 (ho j hj).le hp
  have hs : study (up X t) := ⟨(hx.upper t ht.le (by linarith)).main,
    box_bound (abs_lt.mp hq.small_u).2.le hq.small_v.le he⟩
  have hc := ready_stage hq 0 5
  have ht' (y : S) (hy : W.slice 0 5 q b y = W.world (up X t)) : W.label y = some i := by
    obtain ⟨j,hj,_,hr⟩ := (W.world_fibre hc.config b hs hy).2
    have hji : j = i := by_contradiction fun hn => (hext t ht.le j hn).ne' hr
    rwa [← hji]
  obtain ⟨y,⟨hy,he'⟩,hy'⟩ := (W.slice_fibre hc b hs i).mp ⟨⟨Nat.zero_le _,i.isLt⟩,he⟩
  refine ⟨t,ht,hu,?_,fun w hw htop => W.air_inside (hx.upper w hw htop),he,
    hext t ht.le,⟨y,he',fun y' h' => hy' y' ⟨ht' y' h',h'⟩⟩,
    fun y' h' => ⟨ht' y' h',W.signed_preimage hf hc b hs h' (ht' y' h')⟩,?_,?_,?_⟩
  · exact W.world_chart.smooth.comp (f := fun w => up X w) (by unfold up; fun_prop)
  · simpa only [W.local_world] using hd
  · rintro w hw hwt ⟨y',hy'⟩
    have hb := hx.upper w hw (by linarith)
    have hsize : WallSwitch.distSq 0 (W.C.toLocal (W.world (up X w))) ≤ (12*W.L)^2 :=
      by nlinarith [W.air_size hb]
    have h := (W.window_fibre _ _ b hsize hy').2
    rw [W.local_world] at h
    obtain ⟨j,_,_,hr⟩ := hc.config.locate hb.main h
    by_cases hj : j = i
    · subst j; exact (hl w hw hwt).ne hr
    exact (hext w hw j hj).ne' hr
  · intro w hw htop
    apply W.entry_access ha hq b (hx.upper w (ht.trans hw).le htop)
    intro j _
    by_cases hj : j = i
    · subst j; exact hh w hw
    exact hext w (ht.trans hw).le j hj

theorem four_access (ha : W.Entry a) (h : Scale r) (M : FourChart r s b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), JoinedIn
      (range (W.run 0 4 (priorFour r s) b (SphereQ.window L)))ᶜ a (W.world (atCenter M L)) := by
  have hx : nearAxis 0 := by norm_num [nearAxis,TestSpheres.corridor]
  filter_upwards [center_air M hx (by norm_num),center_exterior M] with L hh he
  refine W.entry_access ha (h.four_ready _) b hh ?_
  intro j hj
  obtain ⟨i,rfl⟩ := (index_four.all j).mp hj
  exact he i

theorem five_access (hf : SphereQ.Imm f) (ha : W.Entry a) (h : Scale r) (M : FiveChart r s i b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ),
      let q := priorFive r s i (SphereQ.window L)
      let Z := atCenter M L
      (0 < fifthResidual r s i → JoinedIn (range (W.slice 0 5 q b))ᶜ a (W.world Z)) ∧
      (fifthResidual r s i < 0 → ∃ t, W.WallExit a q b i Z t) := by
  filter_upwards [five_center_air h M,center_exterior M,fifth_center_sign h M] with L hx he hs
  have hq : Ready (priorFive r s i (SphereQ.window L)) := h.loop_ready _
  have ho (j) (hj : j ≠ i) : 0 < TestSpheres.residual (priorFive r s i (SphereQ.window L))
      (atCenter M L) (z j) := by
    obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq hj
    exact he j'
  constructor
  · intro hp
    apply W.entry_access ha hq b hx
    intro j _
    by_cases hj : j = i
    · subst j; exact hs.1.mpr hp
    exact ho j hj
  · exact fun hn => W.wall_exit hf ha hq b hx (hs.2.mpr hn) ho

end Mount.Window
