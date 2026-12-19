import LayoutData

/-! # Smoothly varying four longitudinal stops and four source cuts -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core Fit Ready Safe OnAxis Schedule)

variable {F : Movie} {u : U} {L : ℝ} {D : Data F u L} {W : Width}
  {t : ℝ} {x : S} {p : P} {i : J}

structure Editing (D : Data F u L) (W : Width) where
  stop : ℝ → Width
  join : ℝ → Width
  moves : ∀ i, ContDiff ℝ ∞ (fun t => stop t i)
  cuts : ∀ i, ContDiff ℝ ∞ (fun t => join t i)
  valid : ∀ t, Choice D (stop t) (join t) W
  smaller : ∀ t i, join t i ≤ D.join i
  original : Ready D W

namespace Editing
variable (E : Editing D W)

def run (t : ℝ) := (E.valid t).revised.walk 0 L W
def disk (i : J) (t : ℝ) := (E.valid t).revised.arm 0 L W i

theorem disk_smooth (i : J) : ContDiff ℝ ∞ (uncurry (E.disk i)) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × P =>
      Tubes.parameters L (E.stop z.1) (E.join z.1) W i z.2) :=
    Tubes.Adjust.section_smooth (E:=ℝ × P) (v:=Prod.snd) (i:=i) (rim:=D.rim) (L:=fun _ => L) (W:=fun _ => W)
      (stop:=fun z => E.stop z.1) (join:=fun z => E.join z.1)
      contDiff_const contDiff_const contDiff_snd ((E.moves i).comp contDiff_fst)
        ((E.cuts i).comp contDiff_fst) (fun z => ((E.valid z.1).fit i).2)
  have hl := vary_lift (b:=fun z : ℝ × P => E.stop z.1 i) (D.stop i) ((E.moves i).comp contDiff_fst) hp
    (fun z => ((E.valid z.1).shorter i).1)
  exact (D.tube_smooth i 0).comp hl

def fixed : Schedule D where
  time _ := 0
  size _ := L
  gauge _ := W
  time_smooth := contDiff_const
  size_smooth := contDiff_const
  width_smooth _ := contDiff_const
  time_mem _ := ⟨le_rfl,zero_le_one⟩
  valid _ := ⟨E.original,⟨D.positive,le_rfl⟩,fun i => (E.original.fit i).1.2⟩

theorem exterior (h : D.tag 0 x = none) (t : ℝ) :
    ∀ᶠ z : ℝ × P in 𝓝 (t,ctr x), E.run z.1 (param x z.2) = F 0 (param x z.2) := by
  have H := eventually_all.mpr (E.fixed.no_foot (t:=t) (x:=x) h)
  filter_upwards [H] with z hz
  cases he : D.tag 0 (param x z.2) with
  | none => exact (E.valid _).revised.outside _ _ he
  | some r =>
    obtain ⟨i,p⟩ := r
    obtain ⟨hp,hp'⟩ := D.some_tag he
    have hh : E.join z.1 i + 2*W i ≤ ‖p‖ :=
      (add_le_add_left (E.smaller z.1 i) _).trans (hz i p hp')
    have h1 : E.run z.1 (param x z.2) = E.disk i z.1 p :=
      (E.valid _).revised.inside_disk L W he
    exact h1.trans (((E.valid _).safe E.original).collar (i:=i) (t:=0)
      ⟨le_rfl,zero_le_one⟩ hp.le hh |>.trans (congrArg (F 0) hp'))

theorem interior (hf : Regular F) (h : D.tag 0 x = some (i,p)) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × P => E.run z.1 (param x z.2)) (t,ctr x) := by
  obtain ⟨hp,hx⟩ := D.some_tag h
  obtain ⟨_,β,hβ,_,_,he⟩ :=
    D.inverse_rank hf (t:=0) ⟨le_rfl,zero_le_one⟩ hp hx
  let π := fun z : ℝ × P => ((0:ℝ),z.2)
  have hπ : ContDiff ℝ ∞ π := contDiff_const.prodMk contDiff_snd
  have hd := (E.disk_smooth i).comp_contDiffAt (t,ctr x)
    (f:=fun z => (z.1,β (π z))) (contDiffAt_fst.prodMk
      (hβ.comp _ (f:=π) hπ.contDiffAt))
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hπ.continuous.tendsto (t,ctr x)).eventually he] with z hz
  exact (congrArg (E.run z.1) hz.1.symm).trans
    (((E.valid _).safe E.original).whole (t:=0) (i:=i) ⟨le_rfl,zero_le_one⟩ hz.2.le)

theorem allowed (hf : Allowed u F) : Allowed u E.run := by
  constructor
  · rintro ⟨t,x⟩
    apply (smooth_at _ _ _).mpr
    cases he : D.tag 0 x with
    | none =>
      have hs : ContDiff ℝ ∞ (fun z : ℝ × P => F 0 (param x z.2)) :=
        ((hf.smooth.slice 0).comp (param_smooth x)).contDiff.comp contDiff_snd
      exact hs.contDiffAt.congr_of_eventuallyEq (E.exterior he t)
    | some r =>
      obtain ⟨i,p⟩ := r
      exact E.interior hf.regular he t
  intro t
  have hs := (E.valid t).safe E.original
  have hh := (E.valid t).revised.allowed hf (l:=fun _ => L) (w:=fun _ => W)
    contDiff_const (fun _ => contDiff_const) (fun _ _ => hs)
  have h0 := hh.good 0
  rw [Tubes.Data.beginning _ _ _ le_rfl] at h0
  exact h0

end Editing
end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Editing.allowed
