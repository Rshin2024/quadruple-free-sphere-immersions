import DescentAvoid
import Pass

/-!
# Comparing placements by a common omission

To compare unpointed representatives, first choose the two pointed
classes at a nearby common omission. Equality of the pointed classes
gives an actual joined pair of attachments. The unpointed comparison
then follows by taking radii and widths in all four eventual tails.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ
open Attachments (Kit Fits Valid Represents)
open Tubes (Width)

namespace Descent
variable {u : U} {f g : Map} {a b : Y} {K N : Kit} {j k : Width} {x y z : C}

def Carries (f : Map) (a : Y) (x : C) : Prop :=
  ∃ K : Kit, Valid univ f K ∧ JoinedIn (range f)ᶜ a K.center ∧
    ∃ j, Fits K j ∧ Represents univ f K j x

theorem carries_center (hK : Valid univ f K) (hj : Fits K j) (hx : Represents univ f K j x) :
    Carries f K.center x :=
  ⟨K,hK,JoinedIn.refl (fun ⟨y,hy⟩ => hK.clear y hy),j,hj,hx⟩

theorem Carries.clear (h : Carries f a x) : a ∉ range f := by
  obtain ⟨_,_,h,_,_,_⟩ := h
  exact h.source_mem

theorem Carries.move (h : Carries f a x) (hj : JoinedIn (range f)ᶜ b a) :
    Carries f b x := by
  obtain ⟨K,hK,hp,hh⟩ := h
  exact ⟨K,hK,hj.trans hp,hh⟩

theorem forget {v : U} {z : Classes v}
    (hx : Represents univ f K j x) (hy : Represents univ g N k y)
    (h : Represents v f K j z) (h' : Represents v g N k z) : x = y := by
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := (hx.and (hy.and (h.and h'))).exists
  obtain ⟨η,hx',hy',hz,hz'⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  exact hx'.unique hy' (((at_iff hz hz').mpr rfl).mono (subset_univ v))

theorem compare (hp : PointedUnique) (h : Joined {a}ᶜ f g)
    (hx : Carries f a x) (hy : Carries g a y) : x = y := by
  obtain ⟨K,hK,hpK,j,hj,hx⟩ := hx
  obtain ⟨N,hN,hpN,k,hk,hy⟩ := hy
  obtain ⟨b,hf,hg,hfg,hK',hN',h₁,h₂⟩ := near_common h hK hN
  obtain ⟨v,hv⟩ := hK'.represents hf isClosed_singleton.isOpen_compl hj
  obtain ⟨w,hw⟩ := hN'.represents hg isClosed_singleton.isOpen_compl hk
  have he := hp b hf hg hfg hK' hN' (h₁.trans hpK) (h₂.trans hpN) hj hk hv hw
  subst w
  exact forget hx hy hv hw

theorem unique (hp : PointedUnique) (hf : Good univ f)
    (hx : Carries f a x) (hy : Carries f a y) : x = y := by
  have h : Good {a}ᶜ f := ⟨hf.imm,hf.free,fun z hz => hx.clear ⟨z,hz⟩⟩
  exact compare hp (Joined.refl h) hx hy

theorem pass_system {p : S} {C₀ : WallSwitch.Ambient} {L : ℝ} (h : WallSwitch.Wall f p univ C₀ L)
    (hf : Good univ f) :
    ∃ z : C, Carries f (C₀.toWorld (WallSwitch.origin L)) z ∧
      Carries f (C₀.toWorld (WallSwitch.origin (-L))) z := by
  let k : WallSwitch.Signs := fun _ => 1
  have hk : WallSwitch.Good k := fun _ => Or.inr rfl
  have ha : WallSwitch.Sign 1 := Or.inr rfl
  have hb : WallSwitch.Sign (-1) := Or.inl rfl
  have h₁ := Attachments.Pass.valid h ha hk
  have h₂ := Attachments.Pass.valid h hb hk
  have hf₁ := Attachments.Pass.fits h ha hk
  have hf₂ := Attachments.Pass.fits h hb hk
  obtain ⟨x,hx⟩ := h₁.represents hf isOpen_univ hf₁
  obtain ⟨y,hy⟩ := h₂.represents hf isOpen_univ hf₂
  have he := Attachments.Pass.same_class h hk hf isOpen_univ hx hy
  subst y
  have hc := carries_center h₁ hf₁ hx
  have hd := carries_center h₂ hf₂ hy
  rw [Attachments.Pass.kit_center,one_mul] at hc
  rw [Attachments.Pass.kit_center,neg_one_mul] at hd
  exact ⟨x,hc,hd⟩

end Descent
end SphereQ
end
