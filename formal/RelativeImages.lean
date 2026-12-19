import RelativeRescale
import RelativeObstruction

/-!
# Endpoint comparison using only the embedded images

Endpoint parametrizations are allowed to change throughout each disk.
They are assumed regular and injective in the interior. Equality of
the four labelled images of the closed disks, together with the
prescribed rim positions, suffices to identify the signed weight.
-/

noncomputable section
open Set Filter Function MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

structure SameDisk (R u : ℝ) (f g : Plane → Pt) : Prop where
  images : f '' closedFootprint R u = g '' closedFootprint R u
  embedded : InjOn f (footprint R u)
  rank : ∀ p ∈ footprint R u, Injective (fderiv ℝ f p)

structure SameImages (R u : ℝ) (f : TripleMap) (g : Plane → Pt)
    (f' : TripleMap) (g' : Plane → Pt) : Prop where
  first : ∀ i, SameDisk R 0 (f i) (f' i)
  last : SameDisk R u g g'

structure ModelEnd (R u : ℝ) (a : Fin 3 → ℝ) (f : TripleMap) (g : Plane → Pt) : Prop where
  first : ∀ i, Disk R 0 (f i)
  last : Disk R u g
  edge₃ : ∀ i, EqOn (f i) (original i) (closedFootprint R 0 \ footprint R 0)
  edge₄ : EqOn g (flat a u) (closedFootprint R u \ footprint R u)
  regular : Transverse R u f g

structure Readback (R u : ℝ) (f : TripleMap) (g : Plane → Pt)
    (f' : TripleMap) (g' : Plane → Pt) (r : Fin 3 → Plane → Plane) (s : Plane → Plane) : Prop where
  first : ∀ i, Positive (footprint R 0) (f i) (f' i) (r i)
  last : Positive (footprint R u) g g' s

variable {R u t : ℝ} {a c : Fin 3 → ℝ} {f f' : TripleMap} {g g' : Plane → Pt}
  {F : TripleFilm} {G : Params → Pt} {h : ℝ → ℝ}
  {r : Fin 3 → Plane → Plane} {s : Plane → Plane}

theorem SameDisk.interior (h : SameDisk R u g g')
    (hg : Sheet (sphereBall R) (footprint R u) (closedFootprint R u) g) (hg' : Disk R u g') :
    g '' footprint R u = g' '' footprint R u := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,_,he⟩ := h.images ▸ (show g p ∈ g '' closedFootprint R u from
      ⟨p,hg.sub hp,rfl⟩)
    exact ⟨q,(hg'.interior q).mp (he.symm ▸ hg.inside hp),he⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := h.images.symm ▸ (show g' p ∈ g' '' closedFootprint R u from
    ⟨p,hg.sub hp,rfl⟩)
  exact ⟨q,hg.proper _ hq (he.symm ▸ (hg'.interior p).mpr hp),he⟩

theorem SameDisk.positive (h : SameDisk R u g g')
    (hg : Sheet (sphereBall R) (footprint R u) (closedFootprint R u) g)
    (hg' : Disk R u g') (hb : EqOn g g' (closedFootprint R u \ footprint R u)) :
    ∃ s, Positive (footprint R u) g g' s :=
  hg.reparametrize h.embedded h.rank hg'.smooth hg'.inj hg'.rank hb (h.interior hg hg')

theorem derive_readback (H : Prescribed R a h F G) (ht : t ∈ time) (hu : h t = u)
    (M : ModelEnd R u a f' g') (P : SameImages R u (sheets F t) (slice G t) f' g') :
    ∃ r s, Readback R u (sheets F t) (slice G t) f' g' r s := by
  subst u
  have hf (i) : ∃ r, Positive (footprint R 0) (sheets F t i) (f' i) r := by
    have h₀ := (H.retained i).at_time ht
    rw [disks,closedDisks,disc_slice,closed_slice _ _ ht] at h₀
    refine (P.first i).positive h₀ (M.first i) ?_
    intro p hp
    exact (H.fixed i (p,t) ⟨⟨ht,hp.1⟩,hp.2⟩).trans (M.edge₃ i hp).symm
  choose r hr using hf
  have h₁ := H.fourth.at_time ht
  rw [disc_slice,closed_slice _ _ ht] at h₁
  obtain ⟨s,hs⟩ := P.last.positive h₁ M.last
    (fun p hp => (H.moving (p,t) ⟨⟨ht,hp.1⟩,hp.2⟩).trans (M.edge₄ hp).symm)
  exact ⟨r,s,hr,hs⟩

theorem Readback.transfer (h : Readback R u f g f' g' r s) (M : ModelEnd R u a f' g')
    (P : SameImages R u f g f' g') : Transverse R u f g := by
  refine ⟨fun i => (P.first i).embedded,P.last.embedded,P.last.rank,?_⟩
  intro p hp hz
  have hm : change3 r p ∈ places (firstDomains R) := fun i => (h.first i).bij.1 (hp i)
  have he : difference f' (change3 r p) = 0 := by
    rw [difference_zero]
    intro i
    exact ((h.first i).values _ (hp i)).symm.trans
      (((difference_zero _ _).mp hz i).trans ((h.first 2).values _ (hp 2)))
  rw [det_change h.first hp]
  exact mul_ne_zero (Finset.prod_pos (fun i _ => (h.first i).det _ (hp i))).ne'
    (M.regular.det _ hm he)

theorem Readback.common (h : Readback R u f g f' g' r s) (x : Pt) :
    Common (firstDomains R) f x ↔ Common (firstDomains R) f' x :=
  forall_congr' fun i => by unfold firstDomains; rw [(h.first i).images]

theorem Readback.all (h : Readback R u f g f' g' r s) {x : Pt} (hx : MeetsAll R u f g x) :
    MeetsAll R u f' g' x := ⟨(h.common x).mp hx.1,h.last.images ▸ hx.2⟩

theorem Readback.weight_eq (h : Readback R u f g f' g' r s)
    (M : ModelEnd R u a f' g') (P : SameImages R u f g f' g') (c : Fin 3 → ℝ) (ε : ℝ) :
    diskWeight R u f g c ε = diskWeight R u f' g' c ε := by
  classical
  apply finsum_congr
  intro x
  by_cases hx : Common (firstDomains R) f x
  · obtain ⟨p,hp,hz,he⟩ := (common_iff _ _ _).mp hx
    have hm : change3 r p ∈ places (firstDomains R) := fun i => (h.first i).bij.1 (hp i)
    have ht : Hit f' (change3 r p) x :=
      fun i => ((h.first i).values _ (hp i)).symm.trans
        (((difference_zero _ _).mp hz i).trans he)
    have h₁ := term_at (h.transfer M P).first hp hz (sphereBall R) (footprint R u) g c ε
    have h₂ := term_at M.regular.first hm ht.difference (sphereBall R) (footprint R u) g' c ε
    rw [he,sign_change h.first hp,h.last.indicator] at h₁
    rw [show image3 f' (change3 r p) = x from ht 2] at h₂
    exact h₁.trans h₂.symm
  rw [term,if_neg hx,term,if_neg ((h.common x).not.mp hx)]

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.Readback.weight_eq
