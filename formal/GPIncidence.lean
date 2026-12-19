import GPSard
import GPStable

/-!
# Transverse quadruples and absence of fivefold points

The unknowns are time, one pair of source coordinates per sheet, and
the common image point. Every incidence equation has three components.
The polynomial parameters vary these equations independently. The
parameter measure is the same in the four- and five-sheet systems.
-/

noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology
namespace SphereQ.GP

abbrev Data (k : ℕ) := ℝ × (Fin k → P) × Y
abbrev Equations (k : ℕ) := Fin k → Y

theorem data_dim (k : ℕ) : Module.finrank ℝ (Data k) = 1 + (k*2+3) := by
  simp [Data,P,Y,Module.finrank_prod,Module.finrank_pi_fintype]

theorem equations_dim (k : ℕ) : Module.finrank ℝ (Equations k) = k*3 := by
  simp [Equations,Y,Module.finrank_prod,Module.finrank_pi_fintype]

def anchor : S := ⟨EuclideanSpace.single 0 1,by simp⟩
def origin (b : Bool) : S := if b then anchor else -anchor

theorem atlas (x : S) : ∃ b, x ∈ (chartAt P (origin b)).source := by
  have h (c : S) : (chartAt P c).source = {-c}ᶜ := by
    have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
    exact stereographic'_source (-c)
  by_cases he : x = -anchor
  · refine ⟨false,?_⟩
    rw [h,he]
    simp only [origin,Bool.false_eq_true,if_false,neg_neg,mem_compl_iff,mem_singleton_iff]
    intro hz
    have hh := congrArg (fun x : S => x.val 0) hz
    norm_num [anchor] at hh
  · exact ⟨true,by rw [h]; exact he⟩

variable {k : ℕ} {F : Movie} {B : Coeff}

def points (c : Fin k → S) (z : Data k) (i : Fin k) := param (c i) (z.2.1 i)

def system (F : Movie) (c : Fin k → S) (z : Data k) : Equations k :=
  fun i => F z.1 (points c z i) - z.2.2

def family (F : Movie) (c : Fin k → S) (w : Data k × Coeff) : Equations k :=
  system (vary F w.2) c w.1

theorem system_smooth (hs : Smooth F) (c : Fin k → S) :
    ContDiff ℝ ∞ (system F c) := by
  apply contDiff_pi.mpr
  intro i
  have hu : ContDiff ℝ ∞ (fun z : Data k => (z.1,z.2.1 i)) :=
    contDiff_fst.prodMk ((contDiff_apply ℝ P i).comp contDiff_snd.fst)
  exact ((spatial_smooth hs (c i)).comp hu).sub contDiff_snd.snd

theorem family_smooth (hs : Smooth F) (c : Fin k → S) :
    ContDiff ℝ ∞ (family F c) := by
  apply contDiff_pi.mpr
  intro i
  have hu : ContDiff ℝ ∞ (fun w : Data k × Coeff => ((w.2,w.1.1),w.1.2.1 i)) :=
    (contDiff_snd.prodMk contDiff_fst.fst).prodMk
      ((contDiff_apply ℝ P i).comp contDiff_fst.snd.fst)
  exact ((vary_joint hs (c i)).comp hu).sub contDiff_fst.snd.snd

def adjustable (t : ℝ) (p : Fin k → S) : Coeff →L[ℝ] Equations k :=
  ContinuousLinearMap.pi fun i => cutoff t •
    ContinuousLinearMap.apply ℝ Y (feature (p i).val)

theorem adjustable_onto (hk : k ≤ 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {p : Fin k → S} (hp : Injective p) : Surjective (adjustable t p) := by
  intro y
  obtain ⟨B,hB⟩ := interpolation hk hp (fun i => (cutoff t)⁻¹ • y i)
  refine ⟨B,?_⟩
  ext i : 1
  change cutoff t • B (feature (p i).val) = y i
  rw [hB,smul_inv_smul₀ (cutoff_pos ht).ne']

theorem family_onto (hs : Smooth F) (hk : k ≤ 5) {c : Fin k → S} {z : Data k}
    (ht : z.1 ∈ Ioo (0 : ℝ) 1) (hp : Injective (points c z)) (B : Coeff) :
    Surjective (fderiv ℝ (family F c) (z,B)) := by
  let j := ContinuousLinearMap.inr ℝ (Data k) Coeff
  let M := adjustable z.1 (points c z)
  have hj : HasFDerivAt (fun b => (z,b)) j B :=
    (hasFDerivAt_const z B).prodMk (hasFDerivAt_id B)
  have he : family F c ∘ (fun b => (z,b)) = (fun b => system F c z + M b) := by
    funext b i
    change F z.1 (points c z i) + cutoff z.1 • b (feature (points c z i).val) - z.2.2 =
      F z.1 (points c z i) - z.2.2 + cutoff z.1 • b (feature (points c z i).val)
    abel
  have hd := ((family_smooth hs c).differentiable (by simp) (z,B)).hasFDerivAt.comp B hj
  rw [he] at hd
  have hm := hd.unique (M.hasFDerivAt.const_add (system F c z))
  intro y
  obtain ⟨b,hb⟩ := adjustable_onto hk ht hp y
  exact ⟨j b,(DFunLike.congr_fun hm b).trans hb⟩

def excluded (F : Movie) (k : ℕ) : Set Coeff :=
  ⋃ b : Fin k → Bool, exceptional (family F (origin ∘ b))

theorem excluded_null (hs : Smooth F) (k : ℕ) (hk : 4 ≤ k) :
    (Measure.addHaar : Measure Coeff) (excluded F k) = 0 := by
  have hd : Module.finrank ℝ (Data k) ≤ Module.finrank ℝ (Equations k) := by
    rw [data_dim,equations_dim]
    omega
  exact measure_iUnion_null fun _ => exceptional_null (family_smooth hs _) hd

def RegularSystems (F : Movie) (k : ℕ) : Prop :=
  ∀ (b : Fin k → Bool) (z : Data k), z.1 ∈ Ioo (0 : ℝ) 1 →
    Injective (points (origin ∘ b) z) → system F (origin ∘ b) z = 0 →
      Surjective (fderiv ℝ (system F (origin ∘ b)) z)

theorem regular_systems (hs : Smooth F) (hk : k ≤ 5) (hB : B ∉ excluded F k) :
    RegularSystems (vary F B) k := by
  intro b z ht hp hz
  let c := origin ∘ b
  have hD : partialD (family F c) (z,B) = fderiv ℝ (system (vary F B) c) z :=
    partialD_eq (family_smooth hs c) _ _
  by_contra hn
  apply hB
  refine mem_iUnion.mpr ⟨b,(z,B),⟨hz,family_onto hs hk ht hp B,?_⟩,rfl⟩
  change ¬Surjective (partialD (family F c) (z,B))
  rwa [hD]

theorem regular_perturbation {u : U} (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) :
    ∀ᶠ B in 𝓝 (0 : Coeff), Regular (vary F B) ∧ (∀ t x, vary F B t x ∈ u) :=
  (vary_regular h).and (vary_inside h.1 hu hf)

/-- Every neighbourhood of zero parameters contains an admissible
perturbation simultaneously regular on all the incidence charts. -/
theorem polynomial_step {u : U} (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) (V : Set Coeff) (hV : V ∈ 𝓝 0) :
    ∃ B ∈ V, Regular (vary F B) ∧ (∀ t x, vary F B t x ∈ u) ∧
      RegularSystems (vary F B) 4 ∧ RegularSystems (vary F B) 5 := by
  let bad := excluded F 4 ∪ excluded F 5
  let μ := (Measure.addHaar : Measure Coeff)
  have hm : μ bad = 0 :=
    measure_union_null (excluded_null h.1 4 le_rfl) (excluded_null h.1 5 (by decide))
  have hnear := (eventually_mem_set.mpr hV).and (regular_perturbation h hu hf)
  obtain ⟨W,hw,ho,h₀⟩ := _root_.mem_nhds_iff.mp hnear
  have hn : ¬W ⊆ bad := fun h' =>
    ho.measure_ne_zero μ ⟨0,h₀⟩ (measure_mono_null h' hm)
  obtain ⟨B,hB,hout⟩ := not_subset.mp hn
  have hv := hw hB
  exact ⟨B,hv.1,hv.2.1,hv.2.2,regular_systems h.1 (by decide)
    (fun he => hout (.inl he)),regular_systems h.1 le_rfl (fun he => hout (.inr he))⟩

end SphereQ.GP
end
#print axioms SphereQ.GP.polynomial_step
