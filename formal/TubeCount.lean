import TubeBall

/-!
# Actual preimages in the protected ball

The local label count is applied to the fibre in question. Globally a
single tube is allowed to cross itself. No assumption of global
injectivity on that sheet is made.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedRound (ThreeAt hits threeOfFour)

variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J}
    {p : P} {X : Y} {x y : S}

theorem three_fibre (f : Map) (label : S → J) (X : Y)
    (hi : ∀ x y, label x = label y → f x = X → f y = X → x = y) :
    ThreeAt f X ↔ threeOfFour (hits label f X) := by
  let A := {x // f x = X}
  let g : A → Y := fun x => f x.val
  let l : A → J := fun x => label x.val
  have hin : ∀ x y, l x = l y → g x = g y → x = y :=
    fun x y hl _ => Subtype.ext (hi _ _ hl x.property y.property)
  have h : ThreeAt f X ↔ ThreeAt g X := by
    constructor
    · rintro ⟨p,hp,hh⟩
      exact ⟨fun j => ⟨p j,hh j⟩,fun _ _ he => hp (congrArg Subtype.val he),hh⟩
    rintro ⟨p,hp,hh⟩
    exact ⟨Subtype.val ∘ p,Subtype.val_injective.comp hp,hh⟩
  have hl : hits l g X = hits label f X := by
    funext j
    exact propext ⟨fun ⟨x,hj,hx⟩ => ⟨x.val,hj,hx⟩,fun ⟨x,hj,hx⟩ => ⟨⟨x,hx⟩,hj,hx⟩⟩
  rw [h,MarkedRound.three_iff l g X hin,hl]

def Data.label (D : Data F u L) (t : ℝ) (x : S) : J :=
  (D.tag t x).elim 0 Prod.fst

theorem Data.label_tag (D : Data F u L) (h : D.tag t x = some (i,p)) :
    D.label t x = i := by rw [Data.label,h];rfl

theorem Data.inner_source (D : Data F u L) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : D.insideBall t X) (h : D.walk t a W x = X) :
    ∃ p, ‖p‖ < D.rim (D.label t x) ∧ D.foot (D.label t x) t p = x ∧
      D.arm t a W (D.label t x) p = X := by
  cases he : D.tag t x with
  | none =>
    rw [D.outside a W he] at h
    exact (D.not_old ht x (h.symm ▸ hx)).elim
  | some z =>
    obtain ⟨i,p⟩ := z
    obtain ⟨hp,hq⟩ := D.some_tag he
    rw [D.label_tag he]
    exact ⟨p,hp,hq,(D.inside_disk a W he).symm.trans h⟩

namespace Safe
variable {D : Data F u L} (H : Safe D a W)
include H

theorem inside_label (ht : t ∈ Icc (0:ℝ) 1) (hx : D.insideBall t X) (i : J) :
    hits (D.label t) (D.walk t a W) X i ↔ incidence a W ((D.ambient t).toLocal X) i := by
  rw [← H.inner_iff ht hx i]
  constructor
  · rintro ⟨x,rfl,he⟩
    obtain ⟨p,hp,_,hx'⟩ := D.inner_source ht hx he
    exact ⟨p,hp,hx'⟩
  rintro ⟨p,hp,he⟩
  exact ⟨D.foot i t p,D.label_tag ((D.tag_iff ht).mpr ⟨hp,rfl⟩),
    (D.on_foot a ht W hp).trans he⟩

theorem inside_unique (ht : t ∈ Icc (0:ℝ) 1) (hx : D.insideBall t X)
    (hl : D.label t x = D.label t y) (h1 : D.walk t a W x = X)
    (h2 : D.walk t a W y = X) : x = y := by
  obtain ⟨p,hp,hpx,hpx'⟩ := D.inner_source ht hx h1
  obtain ⟨r,hr,hry,hry'⟩ := D.inner_source ht hx h2
  rw [hl] at hp hpx hpx'
  rw [H.inner_injective ht hp hr hx hpx' hry'] at hpx
  exact hpx.symm.trans hry

theorem inside_free (ht : t ∈ Icc (0:ℝ) 1) (hx : D.insideBall t X)
    (pts : Fin 4 → S) (hi : Injective pts) (hh : ∀ i, D.walk t a W (pts i) = X) : False := by
  have hl : Injective (D.label t ∘ pts) :=
    fun i j h => hi (H.inside_unique ht hx h (hh i) (hh j))
  have ho := Finite.surjective_of_injective hl
  apply H.no_common ((D.ambient t).toLocal X)
  intro i
  obtain ⟨j,hj⟩ := ho i
  exact (H.inside_label ht hx i).mp ⟨pts j,hj,hh j⟩

theorem inside_three (ht : t ∈ Icc (0:ℝ) 1) (hx : D.insideBall t X) :
    ThreeAt (D.walk t a W) X ↔ (D.ambient t).toLocal X ∈ relativeTriples a W := by
  have h : hits (D.label t) (D.walk t a W) X =
      incidence a W ((D.ambient t).toLocal X) := funext fun i => propext (H.inside_label ht hx i)
  rw [three_fibre _ (D.label t) _ (fun _ _ => H.inside_unique ht hx),h,triples_iff]

theorem eight (ht : t ∈ Icc (0:ℝ) 1) :
    {X | D.insideBall t X ∧ ThreeAt (D.walk t a W) X}.ncard = 8 := by
  rw [← H.count]
  symm
  refine Set.ncard_congr (fun X _ => (D.ambient t).toWorld X) ?_
    (fun _ _ _ _ h => (D.ambient t).forward.inj h) ?_
  · intro X h
    have hh : D.insideBall t ((D.ambient t).toWorld X) := by
      rw [Data.insideBall,(D.ambient t).left]
      exact (H.triple_bound h).le
    exact ⟨hh,(H.inside_three ht hh).mpr (by rwa [(D.ambient t).left])⟩
  rintro X ⟨hx,h⟩
  exact ⟨_,(H.inside_three ht hx).mp h,(D.ambient t).right X⟩

end Safe
end SphereQ.Tubes
end
