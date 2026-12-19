import EventNormal

/-!
# Defining functions from parametrized sheets

For each trace map, append a direction on which its prescribed conormal
takes the value one, then invert that four-variable map. The last inverse
coordinate is a defining function with exactly the prescribed derivative.
This simultaneously proves local coverage and uniqueness on a fixed
neighbourhood of the parameters.
-/

noncomputable section
open Set Filter MarkedDisks
open scoped ContDiff Topology

namespace ChartMovie.Crossing

abbrev Patch := ℝ × Plane

def traceMap (m : Patch → Pt) (z : Patch) : World := (z.1, m z)

structure Sheet (m : Patch → Pt) : Prop where
  zero : m 0 = 0
  smooth : Smooth0 m
  rank : Function.Injective (fderiv ℝ (fun p => m (0,p)) 0)

/-- The level function models the embedded trace near zero. Coverage
continues to hold after any further shrinking of the parameter domain. -/
structure Defining (m : Patch → Pt) (g : World → ℝ) : Prop where
  zero : g 0 = 0
  smooth : Smooth0 g
  patch : ∃ U ∈ 𝓝 (0 : Patch), InjOn (traceMap m) U ∧ ∀ z ∈ U, g (traceMap m z) = 0
  cover : ∀ U ∈ 𝓝 (0 : Patch), ∀ᶠ w in 𝓝 0, g w = 0 → ∃ z ∈ U, traceMap m z = w

variable {m : Patch → Pt} {N : World →L[ℝ] ℝ} {d : World}

theorem Sheet.trace_smooth (h : Sheet m) : Smooth0 (traceMap m) := by
  filter_upwards [h.smooth] with z hz
  exact contDiffAt_fst.prodMk hz

theorem Sheet.trace_rank (h : Sheet m) :
    Function.Injective (fderiv ℝ (traceMap m) 0) := by
  have hd := (h.smooth.at_zero.differentiableAt (by simp)).hasFDerivAt
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Patch))).prodMk hd
  let j := ContinuousLinearMap.inr ℝ ℝ Plane
  have hj := hd.comp (0 : Plane) (f := ⇑j) j.hasFDerivAt
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,p⟩ hp
  unfold traceMap at hp
  rw [he.fderiv] at hp
  change (t, fderiv ℝ m 0 (t,p)) = (0,0) at hp
  obtain ⟨rfl,hp⟩ := Prod.mk.inj hp
  have hz : p = 0 := by
    apply (injective_iff_map_eq_zero _).mp h.rank
    change fderiv ℝ (m ∘ ⇑j) 0 p = 0
    rw [hj.fderiv]
    exact hp
  rw [hz]
  rfl

def thickening (m : Patch → Pt) (d : World) (v : Patch × ℝ) : World :=
  traceMap m v.1 + v.2 • d

theorem Sheet.thick_smooth (h : Sheet m) (d : World) : Smooth0 (thickening m d) := by
  have ht : Tendsto (Prod.fst : Patch × ℝ → Patch) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually h.trace_smooth] with v hv
  exact (hv.comp v contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)

theorem Sheet.thick_deriv (h : Sheet m) (d : World) (v : Patch × ℝ) :
    fderiv ℝ (thickening m d) 0 v = fderiv ℝ (traceMap m) 0 v.1 + v.2 • d := by
  have hd := (h.trace_smooth.at_zero.differentiableAt (by simp)).hasFDerivAt
  have ht := hd.comp (0 : Patch × ℝ) (f := Prod.fst) hasFDerivAt_fst
  have he := ht.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Patch × ℝ))).smul_const d)
  exact DFunLike.congr_fun he.fderiv v

theorem Sheet.normal_thick (h : Sheet m)
    (hN : ∀ v, N (fderiv ℝ (traceMap m) 0 v) = 0) (hd : N d = 1) (v : Patch × ℝ) :
    N (fderiv ℝ (thickening m d) 0 v) = v.2 := by
  rw [h.thick_deriv, map_add, map_smul, hd, hN, zero_add, smul_eq_mul, mul_one]

theorem Sheet.thick_inverse (h : Sheet m)
    (hN : ∀ v, N (fderiv ℝ (traceMap m) 0 v) = 0) (hd : N d = 1) :
    ∃ B : World → Patch × ℝ, Inverse0 (thickening m d) B := by
  apply smooth_inverse _ (h.thick_smooth d)
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv₂ : v.2 = 0 := by rw [← h.normal_thick hN hd, hv, map_zero]
    rw [h.thick_deriv, hv₂, zero_smul, add_zero] at hv
    exact Prod.ext ((injective_iff_map_eq_zero _).mp h.trace_rank _ hv) hv₂
  · simp [World,Pt,FixedFoot.Point,Patch,Plane,Module.finrank_prod]
  · simp [thickening,traceMap,h.zero]

theorem Sheet.defining (h : Sheet m)
    (hN : ∀ v, N (fderiv ℝ (traceMap m) 0 v) = 0) (hd : N d = 1) :
    ∃ g : World → ℝ, Defining m g ∧ HasFDerivAt g N 0 := by
  obtain ⟨B,hB⟩ := h.thick_inverse hN hd
  let g := fun w => (B w).2
  refine ⟨g, ⟨congrArg Prod.snd hB.inv_zero,?_,?_,?_⟩,?_⟩
  · filter_upwards [hB.inv_smooth] with w hw
    exact hw.snd
  · let U := {z : Patch | B (traceMap m z) = (z,0)}
    have ht : Tendsto (fun z : Patch => (z, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto _
    have hu : U ∈ 𝓝 (0 : Patch) := by
      change ∀ᶠ z in 𝓝 (0 : Patch), B (traceMap m z) = (z,0)
      simpa only [thickening,zero_smul,add_zero] using ht.eventually hB.left
    refine ⟨U,hu,?_,fun z hz => congrArg Prod.snd (show B (traceMap m z) = (z,0) from hz)⟩
    intro z hz v hv he
    have h₁ : B (traceMap m z) = (z,0) := hz
    have h₂ : B (traceMap m v) = (v,0) := hv
    rw [he,h₂] at h₁
    exact (Prod.mk.inj h₁).1.symm
  · intro U hU
    have ht : Tendsto (fun w => (B w).1) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp (hB.inv_smooth.tends hB.inv_zero)
    filter_upwards [ht.eventually (eventually_mem_set.mpr hU),hB.right] with w hw he
    intro hz
    change (B w).2 = 0 at hz
    refine ⟨(B w).1,hw,?_⟩
    simpa only [thickening,hz,zero_smul,add_zero] using he
  · apply (hB.inv_smooth.at_zero.differentiableAt (by simp)).hasFDerivAt.snd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change (fderiv ℝ B 0 w).2 = N w
    rw [← h.normal_thick hN hd,hB.symm.derivative]

/-- Rows of A are the four cooriented spacetime conormals. -/
structure CrossingSheets (m : Fin 4 → Patch → Pt) (A : World →L[ℝ] Levels) : Prop where
  sheet : ∀ i, Sheet (m i)
  normal : ∀ i v, A (fderiv ℝ (traceMap (m i)) 0 v) i = 0
  independent : Function.Injective A
  triples : SpatialTriples A

theorem defining_functions {m : Fin 4 → Patch → Pt} {A : World →L[ℝ] Levels}
    (h : CrossingSheets m A) :
    ∃ G : World → Levels, Transverse G ∧ fderiv ℝ G 0 = A ∧
      ∀ i, Defining (m i) (fun w => G w i) := by
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank_world
      (f := A.toLinearMap)).mp h.independent
  let N (i : Fin 4) : World →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp A
  have hf (i : Fin 4) : ∃ g : World → ℝ, Defining (m i) g ∧ HasFDerivAt g (N i) 0 := by
    obtain ⟨d,hd⟩ := hs (Pi.single i 1)
    apply (h.sheet i).defining (h.normal i) (d := d)
    change A d i = 1
    rw [hd,Pi.single_eq_same]
  choose g hg hder using hf
  let G : World → Levels := fun w i => g i w
  have hD : fderiv ℝ G 0 = A := by
    have he : HasFDerivAt G (ContinuousLinearMap.pi N) 0 := hasFDerivAt_pi.mpr hder
    rw [he.fderiv]
    rfl
  refine ⟨G, ⟨funext fun i => (hg i).zero, ?_, hD.symm ▸ h.independent,
    hD.symm ▸ h.triples⟩, hD, hg⟩
  have hsm : ∀ᶠ w in 𝓝 0, ∀ i, ContDiffAt ℝ ∞ (g i) w :=
    eventually_all.mpr fun i => (hg i).smooth
  exact hsm.mono fun _ hw => contDiffAt_pi.mpr hw

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.defining_functions
