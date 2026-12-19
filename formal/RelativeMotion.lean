import RelativeChambers

/-!
# Four moving disks

Each of the four disks has its own compact parameter space over time.
The first three rims never meet simultaneously. The third image on
the ordered coincidence set supplies the initial point of a path, and
absence of fourfold points keeps this initial point off disk four.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

abbrev Supports := Fin 3 → Set Plane
abbrev Domains := Fin 3 → Set Params
abbrev TripleFilm := Fin 3 → Params → Pt
abbrev TripleTime := TripleSource × ℝ

def places (d : Supports) : Set TripleSource := {p | ∀ i, p i ∈ d i}
def domains (D : Domains) (t : ℝ) : Supports := fun i => region (D i) t
def sheets (F : TripleFilm) (t : ℝ) : TripleMap := fun i => slice (F i) t
def image3 (f : TripleMap) (p : TripleSource) := f 2 (p 2)

def joint (D : Domains) : Set TripleTime := {z | z.1 ∈ places (domains D z.2)}
def equations (F : TripleFilm) (z : TripleTime) := difference (sheets F z.2) z.1
def position (F : TripleFilm) (z : TripleTime) := image3 (sheets F z.2) z.1
def input (i : Fin 3) (z : TripleTime) := (z.1 i,z.2)

def Common (d : Supports) (f : TripleMap) (x : Pt) := ∀ i, x ∈ f i '' d i
def Rims (D K : Domains) (t : ℝ) : Supports := fun i => region (K i \ D i) t

structure Motion (B : Set Pt) (D K : Domains) (F : TripleFilm)
    (U C : Set Params) (G : Params → Pt) : Prop where
  room : Room B
  first : ∀ i, Film B (D i) (K i) (F i)
  last : Film B U C G
  rims : ∀ t ∈ time, ∀ x, ¬ Common (Rims D K t) (sheets F t) x
  safe : ∀ t ∈ time, ∀ x, Common (domains D t) (sheets F t) x → x ∉ slice G t '' region U t

variable {B : Set Pt} {D K : Domains} {F : TripleFilm}
  {U C : Set Params} {G : Params → Pt} {a : Pt}

theorem input_smooth (i : Fin 3) : ContDiff ℝ ∞ (input i) :=
  ((contDiff_apply ℝ Plane i).comp contDiff_fst).prodMk contDiff_snd

theorem common_iff (d : Supports) (f : TripleMap) (x : Pt) :
    Common d f x ↔ ∃ p ∈ places d, difference f p = 0 ∧ image3 f p = x := by
  constructor
  · intro h
    unfold Common at h
    choose q hq he using h
    exact ⟨q,hq,(difference_zero f q).mpr (fun i => (he i).trans (he 2).symm),he 2⟩
  · rintro ⟨p,hp,hz,rfl⟩ i
    exact ⟨p i,hp i,(difference_zero f p).mp hz i⟩

theorem joint_eq (D : Domains) : joint D = ⋂ i, input i ⁻¹' D i := by
  ext z
  rw [mem_iInter]
  rfl

theorem Motion.opened (h : Motion B D K F U C G) : IsOpen (joint D) := by
  rw [joint_eq]
  exact isOpen_iInter_of_finite fun i => (h.first i).opened.preimage (input_smooth i).continuous

theorem Motion.components (h : Motion B D K F U C G) (i : Fin 3) :
    ContDiffOn ℝ ∞ (F i ∘ input i) (joint D) :=
  (h.first i).smooth.comp (input_smooth i).contDiffOn (fun _ hz => hz i)

theorem Motion.smooth (h : Motion B D K F U C G) :
    ContDiffOn ℝ ∞ (equations F) (joint D) :=
  ((h.components 0).sub (h.components 2)).prodMk ((h.components 1).sub (h.components 2))

theorem Motion.no_escape (h : Motion B D K F U C G) {z : TripleTime} (hz : z ∈ joint K)
    (ht : z.2 ∈ time) (he : equations F z = 0) : z ∈ joint D := by
  have hm : ∀ i, F i (input i z) = position F z := (difference_zero _ _).mp he
  have hx : position F z ∈ B := by
    by_contra hn
    apply h.rims _ ht (position F z)
    intro i
    refine ⟨z.1 i,⟨hz i,?_⟩,hm i⟩
    intro hp
    exact hn ((hm i) ▸ (h.first i).inside (input i z) hp ht)
  exact fun i => (h.first i).proper _ (hz i) ht ((hm i).symm ▸ hx)

theorem Motion.closed_joint (h : Motion B D K F U C G) : IsCompact (joint K) := by
  let V := {p : TripleSource | ∀ i, p i ∈ Prod.fst '' K i}
  have hv : IsCompact V := isCompact_pi_infinite fun i =>
    (h.first i).compact.image continuous_fst
  have ht := (h.first 2).compact.image continuous_snd
  have hc : IsClosed (joint K) := by
    rw [joint_eq]
    exact isClosed_iInter fun i => (h.first i).compact.isClosed.preimage (input_smooth i).continuous
  exact (hv.prod ht).of_isClosed_subset hc fun z hz =>
    ⟨fun i => ⟨input i z,hz i,rfl⟩,input 2 z,hz 2,rfl⟩

theorem Motion.compact (h : Motion B D K F U C G) : IsCompact (tracer (joint D) (equations F)) := by
  let V := joint K ∩ Prod.snd ⁻¹' time
  have hv : IsCompact V := h.closed_joint.inter_right (isClosed_Icc.preimage continuous_snd)
  have he : tracer (joint D) (equations F) = V ∩ (equations F) ⁻¹' {0} := by
    ext z
    exact ⟨fun ⟨hd,hz,ht⟩ => ⟨⟨fun i => (h.first i).sub _ (hd i) ht,ht⟩,hz⟩,
      fun ⟨⟨hk,ht⟩,hz⟩ => ⟨h.no_escape hk ht hz,hz,ht⟩⟩
  rw [he]
  have hf (i) : ContinuousOn (F i ∘ input i) V :=
    (h.first i).on_closed.comp (input_smooth i).continuous.continuousOn (fun _ hz => hz.1 i)
  have hc : ContinuousOn (equations F) V :=
    ((hf 0).sub (hf 2)).prodMk ((hf 1).sub (hf 2))
  exact hv.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hv.isClosed isClosed_singleton)
    inter_subset_left

theorem Motion.study (h : Motion B D K F U C G)
    (ha : ∀ t ∈ time, a ∈ air B (region U t) (slice G t)) :
    Study B (joint D) (equations F) (position F) U C G a := by
  refine ⟨h.room,h.opened,h.smooth,h.components 2,h.compact,?_,h.last,?_,ha⟩
  · exact fun z hz => (h.first 2).inside (input 2 z) (hz.1 2) hz.2.2
  intro z hz
  exact h.safe z.2 hz.2.2 (position F z)
    ((common_iff _ _ _).mpr ⟨z.1,hz.1,hz.2.1,rfl⟩)

theorem Motion.anchor (h : Motion B D K F U C G) {z : Pt}
    (hz : z ∈ closure B) (ho : z ∉ G '' C) :
    ∃ a, ∀ t ∈ time, a ∈ air B (region U t) (slice G t) := by
  have hc := (h.last.compact.image_of_continuousOn h.last.on_closed).isClosed.isOpen_compl
  obtain ⟨a,ha,hb⟩ := mem_closure_iff.mp hz _ hc ho
  refine ⟨a,fun t ht => ⟨hb,?_⟩⟩
  rintro ⟨q,hq,he⟩
  exact ha ⟨(q,t),h.last.sub _ hq ht,he⟩

end SphereQ.Relative
end
