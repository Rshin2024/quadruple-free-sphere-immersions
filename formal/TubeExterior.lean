import TubeCount

/-!
# Injective coding away from the protected ball

Flat points on the flare reparametrize the old foot. They are counted by
their new position in that source disk. All nonflat points of an exterior
fibre have thin solid coordinates. The code is injective on source points,
even if different solids cross at a non-background point.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J}
    {p : P} {X : Y} {x y b : S}

abbrev Skin (D : Data F u L) (W : Width) :=
  {z : Core L D.stop × P // ‖z.2‖ ≤ 2*W z.1.val.1}

def skinMap (D : Data F u L) (W : Width) (t : Time) (z : Skin D W) : Y :=
  solidAt D.tube t z.val

namespace Safe
variable {D : Data F u L} (H : Safe D a W)

def OldCode (t : ℝ) (x b : S) : Prop :=
  (D.tag t x = none ∧ b = x) ∨
  ∃ i p, D.tag t x = some (i,p) ∧ (H.atSec i p).1 = D.stop i ∧
    b = D.foot i t (H.atSec i p).2

def TubeCode (t : ℝ) (x : S) (z : Skin D W) : Prop :=
  let i := z.val.1.val.1
  ∃ p, D.tag t x = some (i,p) ∧ H.atSec i p = (z.val.1.val.2,z.val.2)

def Represents (t : ℝ) (x : S) : S ⊕ Skin D W → Prop :=
  Sum.elim (H.OldCode t x) (H.TubeCode t x)

theorem flat_tag {p : P} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : D.tag t x = some (i,p)) :
    D.tag t (D.foot i t (H.atSec i p).2) = some (i,(H.atSec i p).2) :=
  (D.tag_iff ht).mpr ⟨H.layout.sec_radius H.fit (D.some_tag hx).1,rfl⟩

theorem old_unique (ht : t ∈ Icc (0:ℝ) 1) (hx : H.OldCode t x b)
    (hy : H.OldCode t y b) : x = y := by
  rcases hx with ⟨h1,hx⟩|⟨i,p,h1,hp,hx⟩
  · rcases hy with ⟨_,hy⟩|⟨j,q,h2,_,hy⟩
    · exact hx.symm.trans hy
    rw [← hx,hy,H.flat_tag ht h2] at h1
    contradiction
  rcases hy with ⟨h2,hy⟩|⟨j,q,h2,hq,hy⟩
  · rw [← hy,hx,H.flat_tag ht h1] at h2
    contradiction
  have h₁ := D.some_tag h1
  have h₂ := D.some_tag h2
  obtain ⟨rfl,hv⟩ := D.foot_sep t ht _ _ _ _
    (H.layout.sec_radius H.fit h₁.1).le (H.layout.sec_radius H.fit h₂.1).le (hx.symm.trans hy)
  have he : H.atSec i p = H.atSec i q := Prod.ext (hp.trans hq.symm) hv
  have hh := H.layout.sec_inject H.fit h₁.1.le h₂.1.le he
  exact h₁.2.symm.trans ((congrArg (D.foot i t) hh).trans h₂.2)

theorem thin_unique {z : Skin D W} (hx : H.TubeCode t x z) (hy : H.TubeCode t y z) :
    x = y := by
  obtain ⟨p,h₁,hp⟩ := hx
  obtain ⟨q,h₂,hq⟩ := hy
  obtain ⟨hx',hx''⟩ := D.some_tag h₁
  obtain ⟨hy',hy''⟩ := D.some_tag h₂
  have hh := H.layout.sec_inject H.fit hx'.le hy'.le (hp.trans hq.symm)
  exact hx''.symm.trans ((congrArg (D.foot z.val.1.val.1 t) hh).trans hy'')

theorem code_unique (ht : t ∈ Icc (0:ℝ) 1) {z : S ⊕ Skin D W}
    (hx : H.Represents t x z) (hy : H.Represents t y z) : x = y := by
  cases z with
  | inl b => exact H.old_unique ht hx hy
  | inr w => exact H.thin_unique (z:=w) hx hy

theorem represented (t : Time) (hx : ¬ D.insideBall t.val (D.walk t.val a W x)) :
    ∃ z : S ⊕ Skin D W, H.Represents t.val x z ∧
      Sum.elim (F t.val) (skinMap D W t) z = D.walk t.val a W x := by
  cases h : D.tag t.val x with
  | none => exact ⟨.inl x,Or.inl ⟨h,rfl⟩,(D.outside a W h).symm⟩
  | some r =>
    obtain ⟨i,p⟩ := r
    have hp := (D.some_tag h).1
    have hv := D.inside_disk a W h
    rw [hv] at hx ⊢
    have hg : L/20 ≤ (H.atSec i p).1 := by
      by_contra! hh
      exact hx (H.tip_inside t.property hp.le hh.le)
    rcases (H.section_bounds hp.le).2.lt_or_eq with hh|hh
    · let c : Core L D.stop := ⟨(i,(H.atSec i p).1),hg,hh.le⟩
      let z : Skin D W := ⟨(c,(H.atSec i p).2),H.section_thin hp.le hg hh⟩
      exact ⟨.inr z,⟨p,h,rfl⟩,rfl⟩
    · exact ⟨.inl (D.foot i t.val (H.atSec i p).2),Or.inr ⟨i,p,h,hh,rfl⟩,
        (H.arm_base t.property hp hh).symm⟩

include H in
theorem exterior_four (t : Time) (hX : ¬ D.insideBall t.val X)
    (h : Routing.FourAt (D.walk t.val a W) X) : Routing.FourAt (F t.val) X := by
  have hr : Routing.Compatible (F t.val) (skinMap D W t) :=
    H.ready.route t (fun z : Skin D W => z.val) Subtype.val_injective (fun z => z.property)
  let A := {x // D.walk t.val a W x = X}
  have he (x : A) : ∃ z : S ⊕ Skin D W, H.Represents t.val x.val z ∧
      Sum.elim (F t.val) (skinMap D W t) z = X := by
    obtain ⟨z,hz,hz'⟩ := H.represented (x:=x.val) t (by rwa [x.property])
    exact ⟨z,hz,hz'.trans x.property⟩
  choose g hg hg' using he
  apply hr.outside (F:=D.walk t.val a W) g _ hg' h
  intro x y hxy
  apply Subtype.ext
  exact H.code_unique t.property (hg x) (hxy.symm ▸ hg y)

include H in
theorem four_old (ht : t ∈ Icc (0:ℝ) 1)
    (h : Routing.FourAt (D.walk t a W) X) : Routing.FourAt (F t) X := by
  by_cases hx : D.insideBall t X
  · obtain ⟨pts,hi,hh⟩ := h
    exact (H.inside_free ht hx pts hi hh).elim
  exact H.exterior_four ⟨t,ht⟩ hx h

include H in
theorem free (ht : t ∈ Icc (0:ℝ) 1) (hf : Free (F t)) : Free (D.walk t a W) := by
  rintro X pts ⟨hi,hh⟩
  obtain ⟨q,hq,he⟩ := H.four_old ht (X:=X) ⟨pts,hi,hh⟩
  exact hf X q ⟨hq,he⟩

end Safe
end SphereQ.Tubes
end
