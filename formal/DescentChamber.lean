import DescentColor

/-!
# Independence from the chamber on a generic immersion

A kit in any chamber is obtained by placing a switch endpoint beside a
nearest regular wall. To move between chambers, induct on the finite
wall walk. A crossing identifies two actual stable kits. The intervening
paths only move the reference point of the chamber.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ
open Attachments (Kit Fits Valid Represents)
open Tubes (Width)

namespace Descent
variable {u : U} {f g : Map} {a b : Y} {K N : Kit} {j k : Width} {x y z : C}

open TestSpheres (orientation)

theorem in_chamber (hf : Good univ f) (hp : Access.Pairs f) (ha : a ∉ range f) :
    ∃ x, Carries f a x := by
  obtain ⟨p,C₀,e,R,hR,_,_,hw⟩ := Access.mounting_windows isOpen_univ hf hp ha
  let L := R/2
  have hL : 0 < L := half_pos hR
  obtain ⟨W,hC,hl,_,h⟩ := hw L ⟨hL,half_lt_self hR⟩
  have H : WallSwitch.Wall f p univ C₀ L := by rw [← hC,← hl];exact W.wall
  have he : WallSwitch.Sign (orientation e) := Attachments.Pass.orientation_sign _
  let k : WallSwitch.Signs := fun _ => 1
  have hk : WallSwitch.Good k := fun _ => Or.inr rfl
  have hv := Attachments.Pass.valid H he hk
  have hh := Attachments.Pass.fits H he hk
  obtain ⟨x,hx⟩ := hv.represents hf isOpen_univ hh
  have ha₁ := Access.signed_axis he (r:=5*L) (L:=L) ⟨by linarith,by linarith⟩
  have ha₂ := Access.signed_axis he (r:=L) (L:=L) ⟨hL,by linarith⟩
  have hp₁ : JoinedIn (range f)ᶜ a
      (C₀.toWorld (WallSwitch.origin (orientation e*(5*L)))) := by
    rw [← mul_assoc]
    exact h.joined.mono (fun _ hm => hm.1)
  have hp₂ := Access.same_side H ha₁.1 ha₂.1 ha₁.2 ha₂.2
  refine ⟨x,_,hv,?_,_,hh,hx⟩
  rw [Attachments.Pass.kit_center]
  exact hp₁.trans (hp₂.mono (fun _ hm => hm.2))

theorem along_walk (hp : PointedUnique) (hf : Good univ f)
    {δ : ℝ} (h : Access.Walk univ f δ a b) : Carries f a x ↔ Carries f b x := by
  induction h with
  | free h =>
    have h' := h.mono (V:=(range f)ᶜ) (fun _ hy => hy.2)
    exact ⟨fun hx => hx.move h'.symm,fun hx => hx.move h'⟩
  | cross _ h =>
    obtain ⟨z,h₁,h₂⟩ := pass_system h.wall hf
    exact ⟨fun hx => (unique hp hf h₁ hx) ▸ h₂,fun hx => (unique hp hf h₂ hx) ▸ h₁⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem move_generic (hp : PointedUnique) (hf : Good univ f) (hr : Access.Pairs f)
    (hx : Carries f a x) (hb : b ∉ range f) : Carries f b x := by
  obtain ⟨γ,hγ⟩ := Access.passage hf.imm hr
    (show (univ : U)ᶜ.Countable by simp) ⟨mem_univ a,hx.clear⟩ ⟨mem_univ b,hb⟩
  exact (along_walk hp hf (hγ.walk hf isOpen_univ one_pos)).mp hx

theorem generic_transfer (hp : PointedUnique) (hf : Good univ f)
    (hx : Carries f a x) (hb : b ∉ range f) :
    ∃ g, Joined {b}ᶜ f g ∧ Carries g b x := by
  let W := ({a}ᶜ : U) ∩ {b}ᶜ
  have ho : IsOpen W := isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hw : Good W f := ⟨hf.imm,hf.free,fun p =>
    ⟨fun he => hx.clear ⟨p,he⟩,fun he => hb ⟨p,he⟩⟩⟩
  obtain ⟨g,hg,hr,hj⟩ := Access.generic_joined ho hw
  have h₁ : a ∉ range g := by rintro ⟨p,hp⟩; exact (hg.inside p).1 hp
  have h₂ : b ∉ range g := by rintro ⟨p,hp⟩; exact (hg.inside p).2 hp
  have hg' := hg.mono (subset_univ W)
  obtain ⟨z,hz⟩ := in_chamber hg' hr.pairs h₁
  have he := compare hp (hj.mono inter_subset_left) hx hz
  subst z
  exact ⟨g,hj.mono inter_subset_right,move_generic hp hg' hr.pairs hz h₂⟩

end Descent
end SphereQ
end
