import RelativeBall

/-!
# The relative lemma with the prescribed moving circles

We specialize the abstract conservation theorem to the three coordinate
rims and the translating fourth plane. Properness and prescribed boundary
values suffice. No hypothesis is made on the rank of an interior time
slice. At the ends one uses embedded disks and transverse triples.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK)
open scoped ContDiff Topology
namespace SphereQ.Relative

def firstDomains (R : ℝ) : Supports := fun _ => footprint R 0

structure Proper (R : ℝ) (h : ℝ → ℝ) (G : Params → Pt) : Prop where
  smooth : ContDiffOn ℝ ∞ G (domain R h)
  continuous : ContinuousOn G (closedDomain R h)
  inside : ∀ z ∈ domain R h, z.2 ∈ time → G z ∈ sphereBall R

structure Prescribed (R : ℝ) (a : Fin 3 → ℝ) (h : ℝ → ℝ)
    (F : TripleFilm) (G : Params → Pt) : Prop where
  signs : signOK a
  height : Height R h
  first : ∀ i, Proper R (fun _ => 0) (F i)
  last : Proper R h G
  fixed : ∀ i, ∀ z ∈ closedDisks R i \ disks R i, F i z = original i z.1
  moving : ∀ z ∈ closedDomain R h \ domain R h, G z = flat a (h z.2) z.1

def MeetsAll (R u : ℝ) (f : TripleMap) (g : Plane → Pt) (x : Pt) :=
  Common (firstDomains R) f x ∧ x ∈ g '' footprint R u

def NoFour (R : ℝ) (h : ℝ → ℝ) (F : TripleFilm) (G : Params → Pt) :=
  ∀ t ∈ time, ∀ x, ¬ MeetsAll R (h t) (sheets F t) (slice G t) x

structure Transverse (R u : ℝ) (f : TripleMap) (g : Plane → Pt) : Prop where
  first : ∀ i, InjOn (f i) (footprint R 0)
  last : InjOn g (footprint R u)
  regular : ∀ q ∈ footprint R u, Injective (fderiv ℝ g q)
  det : ∀ p ∈ places (firstDomains R), difference f p = 0 →
    (ordered f (fun _ => 1) p).det ≠ 0

def diskWeight (R u : ℝ) (f : TripleMap) (g : Plane → Pt) (c : Fin 3 → ℝ) (ε : ℝ) :=
  weight (sphereBall R) (firstDomains R) f (footprint R u) g c ε

variable {R u t : ℝ} {a : Fin 3 → ℝ} {h : ℝ → ℝ} {F : TripleFilm} {G : Params → Pt}
  {x : Pt}

theorem original_common (hx : ∀ i, x ∈ range (original i)) : x = pole 0 := by
  obtain ⟨p,hp⟩ := hx 0
  obtain ⟨q,hq⟩ := hx 1
  obtain ⟨r,hr⟩ := hx 2
  have h₁ := congrArg Prod.fst hp.symm
  have h₂ := congrArg (fun y : Pt => y.2.1) hq.symm
  have h₃ := congrArg (fun y : Pt => y.2.2) hr.symm
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem Prescribed.no_rim (H : Prescribed R a h F G) (t : ℝ) (x : Pt) :
    ¬ Common (Rims (disks R) (closedDisks R) t) (sheets F t) x := by
  intro hx
  have hm (i) : ∃ p : Plane, original i p = x ∧ ‖p‖^2 = R^2 := by
    obtain ⟨p,hp,hz⟩ := hx i
    refine ⟨p,(H.fixed i (p,t) hp).symm.trans hz,?_⟩
    have he := (edge (R := R) (h := fun _ => 0) (z := (p,t))).mp hp
    simpa using he.2
  have he := original_common (x := x) (fun i => ⟨_,(hm i).choose_spec.1⟩)
  obtain ⟨p,hp,hr⟩ := hm 0
  have hz := normSq_original 0 p
  rw [hp,he,hr] at hz
  exact (sq_pos_of_pos H.height.pos).ne (by simpa [normSq,pole] using hz)

theorem Prescribed.fourth (H : Prescribed R a h F G) :
    Film (sphereBall R) (domain R h) (closedDomain R h) G := by
  refine H.height.film H.last.smooth H.last.continuous H.last.inside ?_
  intro z hz
  rw [H.moving z hz,flat_sq H.signs]
  exact (edge.mp hz).2

theorem Prescribed.retained (H : Prescribed R a h F G) (i) :
    Film (sphereBall R) (disks R i) (closedDisks R i) (F i) := by
  refine (flat_height H.height.pos).film (H.first i).smooth (H.first i).continuous
    (H.first i).inside ?_
  intro z hz
  rw [H.fixed i z hz,normSq_original]
  simpa using (edge.mp hz).2

theorem Prescribed.motion (H : Prescribed R a h F G) (hn : NoFour R h F G) :
    Motion (sphereBall R) (disks R) (closedDisks R) F (domain R h) (closedDomain R h) G :=
  ⟨sphere_room H.height.pos,H.retained,H.fourth,fun t _ => H.no_rim t,
    fun t ht x hx hy => hn t ht x ⟨hx,hy⟩⟩

theorem Prescribed.pole_omitted (H : Prescribed R a h F G) (hu : |u| = R) :
    Omitted (sphereBall R) (domain R h) (closedDomain R h) G (flat a u 0) := by
  constructor
  · rw [sphereBall,mem_ofPred_eq,flat_sq H.signs]
    simp [← sq_abs u,hu]
  intro z hz ht he
  rw [H.moving z hz] at he
  have hq := congrArg Prod.snd (show (z.1,h z.2) = (0,u) from frame_injective H.signs he)
  exact (H.height.bound _ ht).ne ((congrArg abs hq).trans hu)

theorem Prescribed.reference (H : Prescribed R a h F G) :
    Reference (sphereBall R) (domain R h) (closedDomain R h) G (flat a (h 0))
      0 (axis a) (-R-h 0) (R-h 0) := by
  have ht : (0:ℝ) ∈ time := ⟨le_rfl,zero_le_one⟩
  refine ⟨?_,fun q hq => H.moving (q,0) hq,?_,?_⟩
  · rw [disc_slice,closed_slice _ _ ht]
    exact flat_chord H.signs (H.height.bound _ ht)
  · rw [flat_offset,show h 0 + (-R-h 0) = -R by ring]
    exact H.pole_omitted (by rw [abs_neg,abs_of_pos H.height.pos])
  · rw [flat_offset,show h 0 + (R-h 0) = R by ring]
    exact H.pole_omitted (abs_of_pos H.height.pos)

theorem Prescribed.endpoint (H : Prescribed R a h F G) (ht : t ∈ time)
    (he : Transverse R (h t) (sheets F t) (slice G t)) :
    BoundaryEnd (sphereBall R) (disks R) F (domain R h) (closedDomain R h) G t := by
  refine ⟨he.first,⟨H.fourth.at_time ht,?_,he.last,he.regular⟩,he.det⟩
  rw [disc_slice,footprint_ball]
  exact (convex_ball _ _).isPreconnected

theorem Prescribed.invariant (H : Prescribed R a h F G) (hn : NoFour R h F G)
    (h₀ : Transverse R (h 0) (sheets F 0) (slice G 0))
    (h₁ : Transverse R (h 1) (sheets F 1) (slice G 1))
    {c : Fin 3 → ℝ} {ε : ℝ} (hc : ∀ i, c i ≠ 0) (hε : MarkedAdditional.Signs ε) :
    diskWeight R (h 0) (sheets F 0) (slice G 0) c ε =
      diskWeight R (h 1) (sheets F 1) (slice G 1) c ε := by
  have ht : (1:ℝ) ∈ time := ⟨zero_le_one,le_rfl⟩
  exact (H.motion hn).relative H.reference (H.endpoint ⟨le_rfl,zero_le_one⟩ h₀)
    (H.endpoint ht h₁) ⟨0,footprint_center (H.height.bound _ ht)⟩ hc hε

theorem Prescribed.obstruction (H : Prescribed R a h F G)
    (h₀ : Transverse R (h 0) (sheets F 0) (slice G 0))
    (h₁ : Transverse R (h 1) (sheets F 1) (slice G 1))
    {c : Fin 3 → ℝ} {ε : ℝ} (hc : ∀ i, c i ≠ 0) (hε : MarkedAdditional.Signs ε)
    (hne : diskWeight R (h 0) (sheets F 0) (slice G 0) c ε ≠
      diskWeight R (h 1) (sheets F 1) (slice G 1) c ε) :
    ∃ t ∈ time, ∃ x, MeetsAll R (h t) (sheets F t) (slice G t) x := by
  by_contra! hn
  exact hne (H.invariant hn h₀ h₁ hc hε)

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Prescribed.invariant
#print axioms SphereQ.Relative.Prescribed.obstruction
