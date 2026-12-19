import ConvertMeridian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth source feet on the original sphere

A compact closed set for each label is obtained by excluding all other
open patches. Uniqueness on this closed set gives continuity of the
lift of a moving plane point. Immersion then gives smoothness using a
local smooth left inverse. A radial cutoff extends the lifted disks to
the entire parameter plane while leaving the closed feet unchanged.
-/

noncomputable section
open Set Filter Function Metric ChartMovie ChartMovie.Pasting MarkedDisks
open ChartMovie.Crossing (Covered codes)
open scoped ContDiff Topology Manifold
namespace SphereQ.Convert
open Tubes (J Placement)

variable {f : Map} {F : Movie} {U : J → Set S} {a : Fin 3 → ℝ}
  {L : ℝ} {c : Codes} {α : Placement}

theorem continuous_lift {K : Set S} (hK : IsCompact K) (hf : Continuous f)
    {v : P → Y} (hv : Continuous v) {g : P → S}
    (hg : ∀ p, g p ∈ K ∧ f (g p) = v p)
    (hu : ∀ p x, x ∈ K → f x = v p → x = g p) : Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro D hD
  have he : g ⁻¹' D = v ⁻¹' (f '' (K ∩ D)) := by
    ext p
    constructor
    · intro hp
      exact ⟨g p,⟨(hg p).1,hp⟩,(hg p).2⟩
    · rintro ⟨x,⟨hx,hx'⟩,he⟩
      change g p ∈ D
      exact (hu p x hx he) ▸ hx'
  rw [he]
  exact ((hK.inter_right hD).image hf).isClosed.preimage hv

theorem smooth_lift (hf : Imm f) {g : P → S} (hg : Continuous g)
    (hs : ContDiff ℝ ∞ (f ∘ g)) : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ g := by
  intro p
  let x := g p
  obtain ⟨C,hC⟩ := WallSwitch.ambient_exists (WallSwitch.branch_smooth hf x)
    (WallSwitch.branch_rank hf x)
  let read := fun z : Y => WallSwitch.transverse (C.toLocal z)
  have hr : ContDiff ℝ ∞ read := WallSwitch.transverse.contDiff.comp C.inverse_smooth
  have hpatch : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (WallSwitch.patch x) :=
    (param_smooth x).comp (f := fun p : P => p + ctr x)
      (contDiff_id.add contDiff_const).contMDiff
  have hh : ∀ᶠ y in 𝓝 x, WallSwitch.patch x (read (f y)) = y := by
    filter_upwards [(WallSwitch.local_tends x).eventually (WallSwitch.agrees_wall hC),
      WallSwitch.local_patch x] with y he hy
    rw [hy] at he
    unfold read
    rw [← he,C.left,WallSwitch.transverse_wall,hy]
  apply (hpatch.comp (hr.comp hs).contMDiff p).congr_of_eventuallyEq
  filter_upwards [(hg.tendsto p).eventually hh] with q hq
  exact hq.symm

theorem capped_plane (hL : 0 < L) :
    ∃ β : P → P, ContDiff ℝ ∞ β ∧ (∀ p, ‖β p‖ ≤ 3*L) ∧ ∀ p, ‖p‖ ≤ L → β p = p := by
  let b : ContDiffBump (0 : P) := ⟨2*L,3*L,by linarith,by linarith⟩
  refine ⟨fun p => b p • p,b.contDiff.smul contDiff_id,?_,?_⟩
  · intro p
    change ‖b p • p‖ ≤ 3*L
    rcases le_total ‖p‖ (3*L) with hp|hp
    · rw [norm_smul_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hp
    · have he : b.rOut ≤ dist p 0 := by rw [dist_zero_right]; exact hp
      rw [b.zero_of_le_dist he,zero_smul,norm_zero]
      positivity
  · intro p hp
    have he : ‖p‖ ≤ b.rIn := by change ‖p‖ ≤ 2*L; linarith
    change b p • p = p
    rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr he),one_smul]

structure Feet (c : Codes) (L : ℝ) (α : Placement) : Prop where
  smooth : ∀ i, ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (α i)
  code : ∀ i p, ‖p‖ ≤ L → c 2 (α i p) = some (mark L i p)

theorem Feet.disjoint (h : Feet c L α) (i : J) (p : P) (j : J) (q : P)
    (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) (he : α i p = α j q) : i = j ∧ p = q := by
  have hc : mark L i p = mark L j q :=
    Option.some.inj ((h.code i p hp).symm.trans (by rw [he,h.code j q hq]))
  have hij : i = j := by simpa only [label_mark] using congrArg label hc
  subst j
  exact ⟨rfl,mark_injective L i hc⟩

theorem Feet.original (h : Feet c L α) (hc : Chart F c a L)
    (i : J) (p : P) (hp : ‖p‖ ≤ L) : F 2 (α i p) = old a L i p :=
  (hc.iso 2).original _ _ (h.code i p hp)


theorem feet_exist (h : Covered F U a L) (hf : Imm (F 2)) :
    ∃ α : Placement, Feet (codes F U a L) L α := by
  obtain ⟨β,hβ,hb,hid⟩ := capped_plane h.positive
  let c := codes F U a L
  have hc : Chart F c a L := h.chart
  have hsmall (i : J) (p : P) : normSq (old a L i (β p)) ≤ (60*L)^2 :=
    old_bound h.signs h.positive i (hb p)
  choose α hα using fun i p => hc.cover 2 (mark L i (β p)) (hsmall i p)
  have hm (i : J) (p : P) : α i p ∈ U i := by
    have hh := (h.code_iff.mp (hα i p)).2.1
    rwa [label_mark] at hh
  have he (i : J) (p : P) : F 2 (α i p) = old a L i (β p) :=
    (hc.iso 2).original _ _ (hα i p)
  refine ⟨α,?_,fun i p hp => by simpa only [hid p hp] using hα i p⟩
  intro i
  let K := (⋃ j : J, ⋃ _ : j ≠ i, U j)ᶜ
  have hk : IsCompact K :=
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => h.patches.open_sets j).isClosed_compl.isCompact
  have hmK (p : P) : α i p ∈ K := by
    intro hh
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hh
    exact hj (h.patches.patch_eq hx (hm i p))
  have hu (p : P) (x : S) (hx : x ∈ K) (hx' : F 2 x = old a L i (β p)) :
      x = α i p := by
    have hh := h.fibres 2 _ (hsmall i p)
    obtain ⟨j,hj⟩ := hh.1 x hx'
    have heq : j = i := by
      by_contra hn
      exact hx (mem_iUnion₂.mpr ⟨j,hn,hj⟩)
    rw [heq] at hj
    exact (hh.2 i).unique x hj _ (hm i p) hx' (he i p)
  have hv := (old_smooth a L i).comp hβ
  have hg : Continuous (α i) := continuous_lift hk hf.1.continuous hv.continuous
    (fun p => ⟨hmK p,he i p⟩) hu
  have heq : F 2 ∘ α i = old a L i ∘ β := funext (he i)
  exact smooth_lift hf hg (by rw [heq]; exact hv)

end SphereQ.Convert
end
#print axioms SphereQ.Convert.feet_exist
