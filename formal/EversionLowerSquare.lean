import ParitySmooth

/-!
# Perturbing a regular square relative to all four sides

Use two independent arrays of polynomial coefficients. The first
changes map values by a smooth cutoff on the open square. The other
chooses one fixed height function on the ambient three-space.
-/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity.Variation
open Loops GP

abbrev Coefficients := Coeff × Coeff

def mask (p : Params) : ℝ := cutoff p.1 * cutoff p.2

def adjust (H : Sheet) (d : Coefficients) : Sheet :=
  fun p x => H p x + mask p • d.1 (feature x.val)

def altitude (d : Coefficients) : Height := fun _ x => (d.2 (feature x)).1

theorem mask_smooth : ContDiff ℝ ∞ mask :=
  (cutoff_smooth.comp contDiff_fst).mul (cutoff_smooth.comp contDiff_snd)

theorem mask_pos {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < mask (s,t) := mul_pos (cutoff_pos hs) (cutoff_pos ht)

theorem altitude_smooth (d : Coefficients) : ContDiff ℝ ∞ (uncurry (altitude d)) :=
  (d.2.contDiff.comp (feature_smooth.comp contDiff_snd)).fst

variable {F G : Movie} {H : Sheet} (hd : Deformation F G H)

theorem adjust_zero (H : Sheet) : adjust H 0 = H := by
  funext p x
  simp [adjust]

theorem adjust_off (H : Sheet) (d : Coefficients) {p : Params}
    (h : p ∉ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) : adjust H d p = H p := by
  have hz : mask p = 0 := by
    by_cases hs : p.1 ∈ Ioo (0:ℝ) 1
    · rw [mask,cutoff_off (show p.2 ∉ Ioo (0:ℝ) 1 from fun ht => h ⟨hs,ht⟩),mul_zero]
    · rw [mask,cutoff_off hs,zero_mul]
  funext x
  simp [adjust,hz]

include hd

theorem adjust_smooth (d : Coefficients) :
    ContMDiff Box 𝓘(ℝ,Y) ∞ (uncurry (adjust H d)) := by
  have hm : ContMDiff Box 𝓘(ℝ,ℝ) ∞ (fun z : Params × S => mask z.1) :=
    (cutoff_smooth.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).mul
      (cutoff_smooth.contMDiff.comp (contMDiff_snd.comp contMDiff_fst))
  exact hd.smooth.add (hm.smul ((d.1.contDiff.contMDiff.comp feature_sphere).comp contMDiff_snd))

def family (z : Coefficients × Params) : Surface :=
  ⟨adjust H z.1 z.2,(adjust_smooth hd z.1).uncurry_left Square (𝓡 2) 𝓘(ℝ,Y) z.2⟩

theorem family_first : FirstOrder (family hd) := by
  constructor
  · exact (hd.smooth.continuous.comp (continuous_fst.snd.prodMk continuous_snd)).add
      ((mask_smooth.continuous.comp continuous_fst.snd).smul
        (continuous_fst.fst.fst.clm_apply (feature_sphere.continuous.comp continuous_snd)))
  intro x
  have hs : ContDiff ℝ ∞
      (fun z : (Coefficients × Params) × P => adjust H z.1.1 z.1.2 (param x z.2)) :=
    ((sheet_patch hd x).comp (contDiff_fst.snd.prodMk contDiff_snd)).add
      ((mask_smooth.comp contDiff_fst.snd).smul
        (contDiff_fst.fst.fst.clm_apply ((feature_patch x).comp contDiff_snd)))
  exact spatial_derivative_cont hs

theorem adjust_near : ∀ᶠ d : Coefficients in 𝓝 0, Deformation F G (adjust H d) := by
  have hr : ∀ᶠ d : Coefficients in 𝓝 0, ∀ p ∈ I ×ˢ I, Imm (adjust H d p) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p _
    apply (family_first hd).imm (t:=(0,p))
    change Imm (adjust H 0 p)
    rw [adjust_zero]
    exact hd.rank p
  filter_upwards [hr] with d h
  refine ⟨adjust_smooth hd d,?_,?_,?_,?_,?_⟩
  · intro p
    by_cases hm : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
    · exact h p ⟨Ioo_subset_Icc_self hm.1,Ioo_subset_Icc_self hm.2⟩
    rw [adjust_off H d hm]
    exact hd.rank _
  · intro t; rw [adjust_off H d (by simp),hd.left]
  · intro t; rw [adjust_off H d (by simp),hd.right]
  · intro s; rw [adjust_off H d (by simp),hd.start]
  · intro s; rw [adjust_off H d (by simp),hd.finish]

end SphereQ.Parity.Variation
end
#print axioms SphereQ.Parity.Variation.adjust_near

