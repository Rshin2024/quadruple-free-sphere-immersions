import LayoutRecut

/-! # A uniform width bound under all the needed changes of speed -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core Fit Ready Safe OnAxis)

variable {F : Movie} {u : U} {L : ℝ} {D : Data F u L} {e j W : Width}

structure Choice (D : Data F u L) (e j W : Width) : Prop where
  long : ∀ i, L ≤ e i
  short : ∀ i, e i ≤ D.stop i
  fit : ∀ i, ChartMovie.widthOK L (W i) ∧ MarkedRound.Sizes
    (Tubes.rad L i) (W i) (j i) (e i + Tubes.shift L i) (D.rim i)

namespace Choice

theorem shorter (h : Choice D e j W) : Shorter D.stop e :=
  fun i => ⟨D.positive.trans_le (h.long i),h.short i⟩

theorem room (h : Choice D e j W) (i : J) :
    3 * Tubes.rad L i + j i < e i + Tubes.shift L i := by
  have hw := (h.fit i).2
  linarith [hw.width,hw.stem]

def revised (h : Choice D e j W) : Data F u L where
  positive := D.positive
  stop := e
  join := j
  rim := D.rim
  long := h.long
  room := h.room
  lower := fun i => (h.fit i).2.join
  upper := fun i => by linarith [(h.fit i).2.rim,(h.fit i).2.width]
  foot := D.foot
  foot_cont := D.foot_cont
  foot_sep := D.foot_sep
  inverse := D.inverse
  tube i t := D.tube i t ∘ lift (D.stop i) (e i)
  smooth i := (D.smooth i).comp
    (contDiff_fst.prodMk ((lift_smooth _ _).comp contDiff_snd))
  rank t ht i q hq := pull_rank (h.shorter i).1 (h.short i) (D.tube_smooth i t)
    (D.rank t ht i _ ⟨hq.1.trans (speedup_ge (h.short i) q),
      speedup_le (h.shorter i).1 (h.short i) hq.2⟩)
  base t ht i p hp := by
    change D.tube i t (speedup (D.stop i) (e i) (e i),p) = _
    rw [speedup_end _ (h.shorter i).1]
    exact D.base t ht i p hp
  ambient := D.ambient
  read_cont := D.read_cont
  port := D.port
  axial := D.axial
  euclidean := D.euclidean
  straight t ht i z hz hv := by
    have he : lift (D.stop i) (e i) z = z := Prod.ext
      (speedup_early _ (h.shorter i).1 (by linarith [hz.2,h.long i,D.positive])) rfl
    exact (congrArg (D.tube i t) he).trans (D.straight t ht i z hz hv)
  old_clear := D.old_clear
  end_clear t ht i q hq := D.end_clear t ht i _
    ⟨hq.1.trans (speedup_ge (h.short i) q),speedup_le (h.shorter i).1 (h.short i) hq.2⟩
  inside t ht i q hq := D.inside t ht i _
    ⟨hq.1.trans (speedup_ge (h.short i) q),speedup_le (h.shorter i).1 (h.short i) hq.2⟩
  reserved := D.reserved
  compatible t ht := (D.compatible t ht).restrict injective_id
    (relabelCore_injective h.shorter)

theorem ready (h : Choice D e j W) (H : Ready D W) : Ready h.revised W := by
  refine ⟨h.fit,?_,?_⟩
  · intro t ht i q hq v hv
    obtain ⟨h₁,h₂,h₃⟩ := H.regular t ht i (speedup (D.stop i) (e i) q)
      ⟨hq.1.trans (speedup_ge (h.short i) q),
        speedup_le (h.shorter i).1 (h.short i) hq.2⟩ v hv
    exact ⟨pull_rank (h.shorter i).1 (h.short i) (D.tube_smooth i t) h₁,h₂,
      h₃.imp_left (fun h' => (speedup_ge (h.short i) q).trans_lt h')⟩
  intro t A p hi hp
  let k : Core L e × P → Core L D.stop × P :=
    fun z => (relabelCore h.shorter z.1,z.2)
  have hk : Injective k := by
    intro a b he
    have h' := Prod.mk.inj he
    exact Prod.ext (relabelCore_injective h.shorter h'.1) h'.2
  exact H.route t (k ∘ p) (hk.comp hi) hp

theorem safe (h : Choice D e j W) (H : Ready D W) : Safe h.revised L W :=
  ⟨h.ready H,⟨D.positive,le_rfl⟩,fun i => (h.fit i).1.2⟩

theorem initial (H : Ready D W) : Choice D D.stop D.join W :=
  ⟨D.long,fun _ => le_rfl,H.fit⟩

end Choice
end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Choice.safe
