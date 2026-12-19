import RelativeProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Extending a finite list of choices of paths

Along the compact triple trace the path starts at the common image
and terminates at a fixed point off sheet four. At finitely many
specified parameters we prescribe the entire path. Near each such
parameter we translate a smooth correction of the path already in
place. A bump interpolates this correction inside the open convex
target, with no changes at the two ends of the path.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

structure Room (B : Set Pt) : Prop where
  opened : IsOpen B
  convex : Convex ℝ B

def line (x y : Pt) (t : ℝ) := x + t • (y - x)

structure Route (B : Set Pt) (x a : Pt) (γ : ℝ → Pt) : Prop where
  smooth : ContDiff ℝ ∞ γ
  start : γ 0 = x
  finish : γ 1 = a
  inside : MapsTo γ time B

variable {B : Set Pt} {x a : Pt}

theorem Room.line (hb : Room B) (hx : x ∈ B) (ha : a ∈ B) :
    Route B x a (line x a) := by
  refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const),?_,?_,
    fun _ ht => hb.convex.add_smul_sub_mem hx ha ht⟩
  · simp [Relative.line]
  · simp [Relative.line]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H V : Set E} {X : E → Pt} {ρ : E × ℝ → Pt} {γ : E → ℝ → Pt}

structure Field (B : Set Pt) (H V : Set E) (X : E → Pt) (a : Pt) (ρ : E × ℝ → Pt) : Prop where
  smooth : ContDiffOn ℝ ∞ ρ (H ×ˢ univ)
  route : ∀ w ∈ V, Route B (X w) a (fun s => ρ (w,s))

theorem start_field (hb : Room B) (hX : ContDiffOn ℝ ∞ X H) (hx : MapsTo X V B)
    (ha : a ∈ B) : Field B H V X a (fun z => line (X z.1) a z.2) := by
  have hX' : ContDiffOn ℝ ∞ (fun z : E × ℝ => X z.1) (H ×ˢ univ) :=
    hX.comp contDiffOn_fst (fun _ hz => hz.1)
  exact ⟨hX'.add (contDiffOn_snd.smul (contDiffOn_const.sub hX')),
    fun _ hw => hb.line (hx hw) ha⟩

theorem move_inside (hb : Room B) (hH : IsOpen H) (hV : V ⊆ H)
    (hρ : Field B H V X a ρ) {w : E} (hw : w ∈ V)
    {δ : ℝ → Pt} (hδ : Route B (X w) a δ) :
    ∀ᶠ u in 𝓝 w, ∀ s ∈ time, ρ (u,s) + (δ s - ρ (w,s)) ∈ B := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have h₁ : ContinuousAt ρ (w,s) :=
    (hρ.smooth.contDiffAt ((hH.prod isOpen_univ).mem_nhds ⟨hV hw,mem_univ _⟩)).continuousAt
  have h₂ : ContinuousAt (fun z : E × ℝ => δ z.2 - ρ (w,z.2)) (w,s) :=
    ((hδ.smooth.continuous.sub (hρ.route w hw).smooth.continuous).comp continuous_snd).continuousAt
  have he : ρ (w,s) + (δ s - ρ (w,s)) ∈ B := by
    rw [add_sub_cancel]
    exact hδ.inside hs
  exact (h₁.add h₂).eventually_mem (hb.opened.mem_nhds he)

theorem adjust_field (hb : Room B) (hρ : Field B H V X a ρ) {w : E} (hw : w ∈ V)
    {δ : ℝ → Pt} (hδ : Route B (X w) a δ) {b : E → ℝ} (hs : ContDiff ℝ ∞ b)
    (hn : ∀ u, b u ∈ time)
    (hβ : ∀ u, b u ≠ 0 → ∀ s ∈ time, ρ (u,s) + (δ s - ρ (w,s)) ∈ B) :
    Field B H V X a (fun z => ρ z + b z.1 • (δ z.2 - ρ (w,z.2))) := by
  have he : ContDiff ℝ ∞ (fun s => δ s - ρ (w,s)) :=
    hδ.smooth.sub (hρ.route w hw).smooth
  refine ⟨hρ.smooth.add ((hs.comp contDiff_fst).contDiffOn.smul
    (he.comp contDiff_snd).contDiffOn),?_⟩
  intro u hu
  have hu' := hρ.route u hu
  have hw' := hρ.route w hw
  refine ⟨hu'.smooth.add (he.const_smul (b u)),?_,?_,?_⟩
  · simp [hu'.start,hδ.start,hw'.start]
  · simp [hu'.finish,hδ.finish,hw'.finish]
  intro s ht
  by_cases h : b u = 0
  · simpa [h] using hu'.inside ht
  have hr := hb.convex.add_smul_sub_mem (hu'.inside ht) (hβ u h s ht) (hn u)
  simpa only [add_sub_cancel_left] using hr

variable [FiniteDimensional ℝ E]

theorem extend_routes (hb : Room B) (hH : IsOpen H) (hV : V ⊆ H)
    (hX : ContDiffOn ℝ ∞ X H) (hx : MapsTo X V B) (ha : a ∈ B)
    (s : Finset E) (hs : (↑s : Set E) ⊆ V)
    (hγ : ∀ u ∈ s, Route B (X u) a (γ u)) :
    ∃ ρ, Field B H V X a ρ ∧ ∀ u ∈ s, (fun t => ρ (u,t)) = γ u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,start_field hb hX hx ha,by simp⟩
  | @insert w s hn ih =>
    have hsub : (↑s : Set E) ⊆ ↑(insert w s) := Finset.coe_subset.mpr (Finset.subset_insert w s)
    have hw := hs (Finset.mem_insert_self w s)
    obtain ⟨ρ,hρ,hfix⟩ := ih (hsub.trans hs) (fun u hu => hγ u (hsub hu))
    have hw' := hγ w (Finset.mem_insert_self w s)
    have hi := move_inside hb hH hV hρ hw hw'
    have hsep : (↑s : Set E)ᶜ ∈ 𝓝 w :=
      s.finite_toSet.isClosed.isOpen_compl.mem_nhds hn
    obtain ⟨b,hb',_,hdb,hbI,hbw⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (inter_mem hi hsep)
    have hβ (u) (hu : b u ≠ 0) := hb' (show u ∈ tsupport b from subset_closure hu)
    refine ⟨_,adjust_field hb hρ hw hw' hdb (fun _ => hbI (mem_range_self _))
      (fun u hu => (hβ u hu).1),?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · funext t
      simp [hbw]
    · have hz : b u = 0 := by_contra fun h' => (hβ u h').2 h
      funext t
      simpa [hz] using congrFun (hfix u h) t

end SphereQ.Relative
end
