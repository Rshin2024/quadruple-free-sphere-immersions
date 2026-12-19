import EventSheets
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Isolating the four sheets on a compact source

A parametrization need only take the neighbourhood filter of its origin
onto the neighbourhood filter of its centre. This holds, for example, for
inverse manifold charts translated to that centre. The open sets produced
below are fixed in the source and disjoint. Every point of the compact
complement is excluded for a whole spacetime neighbourhood.
-/

noncomputable section
open Set Filter MarkedDisks
open scoped ContDiff Topology
namespace ChartMovie.Crossing

variable {S : Type*} [TopologicalSpace S]

def onPatch (f : ℝ → S → Pt) (φ : Plane → S) (z : Patch) := f z.1 (φ z.2)

/-- A centred event on a parametrized source, with four distinct lifts,
no fifth lift and independent trace and triple normals. -/
structure SourceEvent (f : ℝ → S → Pt) (φ : Fin 4 → Plane → S)
    (A : World →L[ℝ] Levels) : Prop where
  continuous : Continuous (Function.uncurry f)
  charts : ∀ i, map (φ i) (𝓝 0) = 𝓝 (φ i 0)
  distinct : Function.Injective (fun i => φ i 0)
  complete : ∀ x, f 0 x = 0 → ∃ i, x = φ i 0
  sheets : CrossingSheets (fun i => onPatch f (φ i)) A

/-- In a given source neighbourhood the fibre is empty or consists of
a unique point according to the specified condition. -/
structure Branch (f : ℝ → S → Pt) (V : Set S) (w : World) (P : Prop) : Prop where
  iff : P ↔ ∃ x ∈ V, f w.1 x = w.2
  unique : ∀ x ∈ V, ∀ y ∈ V, f w.1 x = w.2 → f w.1 y = w.2 → x = y

omit [TopologicalSpace S] in
theorem Branch.congr {f : ℝ → S → Pt} {V : Set S} {w : World} {P Q : Prop}
    (hb : Branch f V w P) (h : Q ↔ P) : Branch f V w Q :=
  ⟨h.trans hb.iff,hb.unique⟩

variable {f : ℝ → S → Pt} {φ : Fin 4 → Plane → S} {A : World →L[ℝ] Levels}
  {G : World → Levels}

theorem Defining.source_branch {g : World → ℝ} {p : Plane → S} {V : Set S}
    (hg : Defining (onPatch f p) g) (hp : map p (𝓝 0) = 𝓝 (p 0))
    (hv : V ∈ 𝓝 (p 0)) :
    ∃ U : Set S, IsOpen U ∧ p 0 ∈ U ∧ U ⊆ V ∧
      ∀ᶠ w in 𝓝 0, Branch f U w (g w = 0) := by
  obtain ⟨D,hD,hin,hzero⟩ := hg.patch
  obtain ⟨T,hT,P,hP,hsub⟩ := mem_nhds_prod_iff.mp hD
  have hi : p '' P ∈ 𝓝 (p 0) := by rw [← hp]; exact image_mem_map hP
  obtain ⟨U,⟨hu,hopen⟩,hU⟩ := (nhds_basis_opens (p 0)).mem_iff.mp (inter_mem hv hi)
  refine ⟨U,hopen,hu,hU.trans inter_subset_left,?_⟩
  have hpre : p ⁻¹' U ∈ 𝓝 (0 : Plane) := by
    have h' : U ∈ map p (𝓝 0) := by rw [hp]; exact hopen.mem_nhds hu
    exact h'
  have hcov := hg.cover (univ ×ˢ (p ⁻¹' U)) (prod_mem_nhds univ_mem hpre)
  have ht : Tendsto (Prod.fst : World → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [hcov,ht.eventually (eventually_mem_set.mpr hT)] with w hw hwT
  have lift (x : S) (hx : x ∈ U) (he : f w.1 x = w.2) :
      ∃ z ∈ D, p z.2 = x ∧ traceMap (onPatch f p) z = w := by
    obtain ⟨q,hq,hx'⟩ := (hU hx).2
    refine ⟨(w.1,q), hsub ⟨hwT,hq⟩,hx', Prod.ext rfl ?_⟩
    change f w.1 (p q) = w.2
    rw [hx',he]
  constructor
  · constructor
    · intro hz
      obtain ⟨z,hz',he⟩ := hw hz
      refine ⟨p z.2,hz'.2,?_⟩
      rw [← he]
      rfl
    · rintro ⟨x,hx,he⟩
      obtain ⟨z,hz,_,rfl⟩ := lift x hx he
      exact hzero z hz
  · intro x hx y hy h₁ h₂
    obtain ⟨z,hz,rfl,he⟩ := lift x hx h₁
    obtain ⟨z',hz',rfl,he'⟩ := lift y hy h₂
    rw [hin hz hz' (he.trans he'.symm)]

/-- Compactness of the source excludes all other preimages uniformly
in time, without imposing any distance lower bound as data. -/
theorem compact_exclusion [CompactSpace S] (hf : Continuous (Function.uncurry f))
    (U : Fin 4 → Set S) (ho : ∀ i, IsOpen (U i))
    (h0 : ∀ x, f 0 x = 0 → ∃ i, x ∈ U i) :
    ∀ᶠ w : World in 𝓝 0, ∀ x, f w.1 x = w.2 → ∃ i, x ∈ U i := by
  let B := {z : World × S | f z.1.1 z.2 = z.1.2} ∩
    (Prod.snd ⁻¹' (⋃ i, U i)ᶜ)
  have hc : IsClosed B := by
    have h : Continuous (fun z : World × S => f z.1.1 z.2) :=
      hf.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (isClosed_eq h continuous_fst.snd).inter
      ((isOpen_iUnion ho).isClosed_compl.preimage continuous_snd)
  have hclosed := isClosedMap_fst_of_compactSpace B hc
  have hmem : (0 : World) ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨w,x⟩,⟨he,hx⟩,hw⟩
    change w = 0 at hw
    subst w
    exact hx (mem_iUnion.mpr (h0 x he))
  filter_upwards [hclosed.isOpen_compl.eventually_mem hmem] with w hw
  intro x hx
  by_contra hn
  exact hw ⟨(w,x),⟨hx,fun h => hn (mem_iUnion.mp h)⟩,rfl⟩

def Fibres (f : ℝ → S → Pt) (U : Fin 4 → Set S) (w : World)
    (P : Fin 4 → Prop) : Prop :=
  (∀ x, f w.1 x = w.2 → ∃ i, x ∈ U i) ∧ ∀ i, Branch f (U i) w (P i)

structure Patches (U : Fin 4 → Set S) : Prop where
  open_sets : ∀ i, IsOpen (U i)
  disjoint : ∀ i j, i ≠ j → Disjoint (U i) (U j)

theorem SourceEvent.isolation [CompactSpace S] [T2Space S] (h : SourceEvent f φ A)
    (hg : ∀ i, Defining (onPatch f (φ i)) (fun w => G w i)) :
    ∃ U : Fin 4 → Set S, Patches U ∧ (∀ i, φ i 0 ∈ U i) ∧
      ∀ᶠ w in 𝓝 0, Fibres f U w (fun i => G w i = 0) := by
  let x := fun i => φ i 0
  obtain ⟨V,hV,hsep⟩ := (finite_range x).t2_separation
  choose U hopen hx hsub hbranch using fun i =>
    (hg i).source_branch (h.charts i) ((hV (x i)).2.mem_nhds (hV (x i)).1)
  have hd (i j) (hne : i ≠ j) : Disjoint (U i) (U j) :=
    (hsep (mem_range_self (f := x) i) (mem_range_self (f := x) j)
      (h.distinct.ne hne)).mono (hsub i) (hsub j)
  have h0 (y : S) (hy : f 0 y = 0) : ∃ i, y ∈ U i := by
    obtain ⟨i,rfl⟩ := h.complete y hy
    exact ⟨i,hx i⟩
  refine ⟨U,⟨hopen,hd⟩,hx,?_⟩
  exact (compact_exclusion h.continuous U hopen h0).and (eventually_all.mpr hbranch)

theorem SourceEvent.define_and_isolate [CompactSpace S] [T2Space S] (h : SourceEvent f φ A) :
    ∃ G U, Transverse G ∧ fderiv ℝ G 0 = A ∧
      (∀ i, Defining (onPatch f (φ i)) (fun w => G w i)) ∧
      Patches U ∧ (∀ i, φ i 0 ∈ U i) ∧
      ∀ᶠ w in 𝓝 0, Fibres f U w (fun i => G w i = 0) := by
  obtain ⟨G,hG,hD,hg⟩ := defining_functions h.sheets
  obtain ⟨U,hU,hx,hfib⟩ := h.isolation hg
  exact ⟨G,U,hG,hD,hg,hU,hx,hfib⟩

end ChartMovie.Crossing
end

#print axioms ChartMovie.Crossing.SourceEvent.define_and_isolate
