import RelativeRoutes

/-!
# Proper disk movies and the combined residual

Open sets specify the interiors of parameter disks, so these disks
may change size with time. Compact supersets carry the rims. Spatial
transversality is not needed for compactness, even on the fourth disk.
-/

noncomputable section
open Set Filter Function MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

abbrev Params := Plane × ℝ

structure Sheet (B : Set Pt) (d k : Set Plane) (g : Plane → Pt) : Prop where
  opened : IsOpen d
  compact : IsCompact k
  smooth : ContDiffOn ℝ ∞ g d
  on_closed : ContinuousOn g k
  sub : d ⊆ k
  inside : MapsTo g d B
  proper : ∀ q ∈ k, g q ∈ B → q ∈ d

structure Film (B : Set Pt) (D K : Set Params) (G : Params → Pt) : Prop where
  opened : IsOpen D
  compact : IsCompact K
  smooth : ContDiffOn ℝ ∞ G D
  on_closed : ContinuousOn G K
  sub : ∀ z ∈ D, z.2 ∈ time → z ∈ K
  inside : ∀ z ∈ D, z.2 ∈ time → G z ∈ B
  proper : ∀ z ∈ K, z.2 ∈ time → G z ∈ B → z ∈ D

def air (B : Set Pt) (d : Set Plane) (g : Plane → Pt) := B \ (g '' d)
def testDomain (d : Set Plane) := d ×ˢ Ioo (0:ℝ) 1

def Walk (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (x a : Pt) (n : ℝ) :=
  ∃ (γ : ℝ → Pt) (s : Finset TestPoint), Route B x a γ ∧
    Simple eTest (testDomain d) (test g γ) s ∧ indexSum eTest (test g γ) s = n

variable {B : Set Pt} {D K : Set Params} {G : Params → Pt}
  {d k : Set Plane} {g : Plane → Pt} {t : ℝ}

theorem Sheet.air_open (h : Sheet B d k g) (hb : Room B) : IsOpen (air B d g) := by
  have he : air B d g = B \ (g '' k) := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      refine ⟨hx,?_⟩
      rintro ⟨q,hq,rfl⟩
      exact hy ⟨q,h.proper q hq hx,rfl⟩
    · exact fun h' => ⟨h'.1,fun hh => h'.2 (image_mono h.sub hh)⟩
  rw [he]
  exact hb.opened.sdiff (h.compact.image_of_continuousOn h.on_closed).isClosed

theorem Sheet.restrict (h : Sheet B d k g) :
    Film B (d ×ˢ univ) (k ×ˢ time) (fun z => g z.1) :=
  ⟨h.opened.prod isOpen_univ,h.compact.prod isCompact_Icc,
    h.smooth.comp contDiffOn_fst (fun _ hz => hz.1),
    h.on_closed.comp continuousOn_fst (fun _ hz => hz.1),
    fun _ hz ht => ⟨h.sub hz.1,ht⟩,fun _ hz _ => h.inside hz.1,
    fun _ hz _ hx => ⟨h.proper _ hz.1 hx,mem_univ _⟩⟩

theorem compact_region {E : Type} [TopologicalSpace E] {U : Set (E × ℝ)} (h : IsCompact U)
    (t : ℝ) : IsCompact (region U t) := by
  have hk := (h.inter_right (isClosed_eq continuous_snd (continuous_const (y := t)))).image
    continuous_fst
  have he : region U t = Prod.fst '' (U ∩ {z | z.2 = t}) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,t),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
      change s = t at hs
      subst s
      exact hy
  rw [he]
  exact hk

theorem Film.at_time (h : Film B D K G) (ht : t ∈ time) :
    Sheet B (region D t) (region K t) (slice G t) :=
  ⟨h.opened.preimage (continuous_id.prodMk continuous_const),compact_region h.compact _,
    h.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hz => hz),
    h.on_closed.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => hz),
    fun _ hz => h.sub _ hz ht,fun _ hz => h.inside _ hz ht,fun _ hz => h.proper _ hz ht⟩

abbrev Survey (E : Type) := (E × TestPoint) × ℝ

def station {E : Type} (p : Survey E) := (p.1.1,p.2)
def fourth {E : Type} (p : Survey E) := (p.1.2.1,p.2)
def moment {E : Type} (p : Survey E) := p.1.2.2
def sight {E : Type} (p : Survey E) := (station p,moment p)

def window {E : Type} (H : Set (E × ℝ)) (D : Set Params) : Set (Survey E) :=
  {p | station p ∈ H ∧ fourth p ∈ D ∧ moment p ∈ Ioo (0:ℝ) 1}

def ray {E : Type} (G : Params → Pt) (ρ : (E × ℝ) × ℝ → Pt) (z : Survey E) :=
  G (fourth z) - ρ (sight z)

def survey {E Z : Type} (f : E × ℝ → Z) (G : Params → Pt) (ρ : (E × ℝ) × ℝ → Pt)
    (z : Survey E) := (f (station z),ray G ρ z)

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : E × ℝ → Z} {X : E × ℝ → Pt} {H : Set (E × ℝ)}
  {ρ : (E × ℝ) × ℝ → Pt} {a : Pt}

structure Study (B : Set Pt) (H : Set (E × ℝ)) (f : E × ℝ → Z) (X : E × ℝ → Pt)
    (D K : Set Params) (G : Params → Pt) (a : Pt) : Prop where
  room : Room B
  opened : IsOpen H
  smooth : ContDiffOn ℝ ∞ f H
  present : ContDiffOn ℝ ∞ X H
  compact : IsCompact (tracer H f)
  inside : MapsTo X (tracer H f) B
  film : Film B D K G
  clear : ∀ u ∈ tracer H f, X u ∉ slice G u.2 '' region D u.2
  refuge : ∀ t ∈ time, a ∈ air B (region D t) (slice G t)

theorem station_smooth : ContDiff ℝ ∞ (station (E := E)) :=
  contDiff_fst.fst.prodMk contDiff_snd

theorem fourth_smooth : ContDiff ℝ ∞ (fourth (E := E)) :=
  contDiff_fst.snd.fst.prodMk contDiff_snd

theorem moment_smooth : ContDiff ℝ ∞ (moment (E := E)) := contDiff_fst.snd.snd
theorem sight_smooth : ContDiff ℝ ∞ (sight (E := E)) := station_smooth.prodMk moment_smooth

theorem Study.window_open (h : Study B H f X D K G a) : IsOpen (window H D) :=
  (h.opened.preimage station_smooth.continuous).inter
    ((h.film.opened.preimage fourth_smooth.continuous).inter
      (isOpen_Ioo.preimage moment_smooth.continuous))

theorem Study.ray_smooth (h : Study B H f X D K G a) (hρ : Field B H (tracer H f) X a ρ) :
    ContDiffOn ℝ ∞ (ray G ρ) (window H D) :=
  (h.film.smooth.comp fourth_smooth.contDiffOn (fun _ hp => hp.2.1)).sub
    (hρ.smooth.comp sight_smooth.contDiffOn (fun _ hp => ⟨hp.1,mem_univ _⟩))

theorem Study.survey_smooth (h : Study B H f X D K G a) (hρ : Field B H (tracer H f) X a ρ) :
    ContDiffOn ℝ ∞ (survey f G ρ) (window H D) :=
  (h.smooth.comp station_smooth.contDiffOn (fun _ hp => hp.1)).prodMk (h.ray_smooth hρ)

def cylinder {E : Type} (V : Set (E × ℝ)) (K : Set Params) : Set (Survey E) :=
  {p | station p ∈ V ∧ fourth p ∈ K ∧ moment p ∈ time}

omit [NormedSpace ℝ E] in
theorem cylinder_compact {V : Set (E × ℝ)} (hv : IsCompact V) (hk : IsCompact K) :
    IsCompact (cylinder V K) := by
  let P := fun z : (E × ℝ) × TestPoint => ((z.1.1,z.2),z.1.2)
  have hc : Continuous P := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have h := (hv.prod ((hk.image continuous_fst).prod (show IsCompact time from isCompact_Icc))).image hc
  have hc' : IsClosed (cylinder V K) :=
    (hv.isClosed.preimage (show Continuous (station (E := E)) from
      continuous_fst.fst.prodMk continuous_snd)).inter
    ((hk.isClosed.preimage (show Continuous (fourth (E := E)) from
      continuous_fst.snd.fst.prodMk continuous_snd)).inter
      (isClosed_Icc.preimage (show Continuous (moment (E := E)) from continuous_fst.snd.snd)))
  exact h.of_isClosed_subset hc' fun p hp =>
    ⟨(station p,p.1.2),⟨hp.1,⟨fourth p,hp.2.1,rfl⟩,hp.2.2⟩,rfl⟩

theorem Study.survey_trace (h : Study B H f X D K G a) (hρ : Field B H (tracer H f) X a ρ) :
    tracer (window H D) (survey f G ρ) =
      cylinder (tracer H f) K ∩ (ray G ρ) ⁻¹' {0} := by
  ext p
  constructor
  · rintro ⟨⟨hp,hq,hs⟩,hz,ht⟩
    exact ⟨⟨⟨hp,congrArg Prod.fst hz,ht⟩,h.film.sub _ hq ht,⟨hs.1.le,hs.2.le⟩⟩,congrArg Prod.snd hz⟩
  · rintro ⟨⟨hp,hq,hs⟩,hz⟩
    have hr := hρ.route (station p) hp
    have he := sub_eq_zero.mp (show G (fourth p) - ρ (station p,moment p) = 0 from hz)
    have ht := hp.2.2
    have hq' := h.film.proper (fourth p) hq ht (he.symm ▸ hr.inside hs)
    have hn : moment p ≠ 0 := by
      intro h0
      rw [h0] at he
      exact h.clear _ hp ⟨p.1.2.1,hq',he.trans hr.start⟩
    have hn' : moment p ≠ 1 := by
      intro h1
      rw [h1] at he
      exact (h.refuge _ ht).2 ⟨p.1.2.1,hq',he.trans hr.finish⟩
    exact ⟨⟨hp.1,hq',lt_of_le_of_ne hs.1 hn.symm,lt_of_le_of_ne hs.2 hn'⟩,
      Prod.ext hp.2.1 hz,ht⟩

theorem Study.survey_compact (h : Study B H f X D K G a) (hρ : Field B H (tracer H f) X a ρ) :
    IsCompact (tracer (window H D) (survey f G ρ)) := by
  rw [h.survey_trace hρ]
  have hc := cylinder_compact h.compact h.film.compact
  have hr : ContinuousOn (ray G ρ) (cylinder (tracer H f) K) :=
    (h.film.on_closed.comp fourth_smooth.continuous.continuousOn (fun _ hp => hp.2.1)).sub
      (hρ.smooth.continuousOn.comp sight_smooth.continuous.continuousOn
        (fun _ hp => ⟨hp.1.1,mem_univ _⟩))
  exact hc.of_isClosed_subset (hr.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    inter_subset_left

end SphereQ.Relative
end
