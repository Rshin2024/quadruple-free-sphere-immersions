import EversionTraceData
import SphereParity

/-!
# A polynomial variation with independent time and spatial jets

The sphere equations are kept separate from the image coordinates.
Off the sphere the polynomial perturbation uses the raw vector. This
gives full control of its ambient derivative at any pair of points.
-/
noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold
namespace SphereQ.Trace
open GP

abbrev Coefficients := Coeff × Coeff

def offset (b : Coefficients) (t : ℝ) (x : V) :=
  b.1 (feature x) + t • b.2 (feature x)

def perturb (b : Coefficients) (w : World) :=
  cutoff w.1 • vector (offset b w.1 w.2)

def extend (F : Movie) (b : Coefficients) : Raw :=
  fun w => vector (F w.1 (radial w.2)) + perturb b w

def variation (F : Movie) (b : Coefficients) : Movie :=
  fun t x => F t x + cutoff t • offset b t (unit x)

theorem offset_line (d b : Coefficients) (t r : ℝ) (x : V) :
    offset (d+r • b) t x = offset d t x + r • offset b t x := by
  simp only [offset,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_apply,smul_apply,smul_add]
  rw [smul_comm t r]
  abel

theorem extend_line (F : Movie) (d b : Coefficients) (r : ℝ) (w : World) :
    extend F (d+r • b) w = extend F d w + r • perturb b w := by
  rw [extend,extend,perturb,perturb,perturb,offset_line,map_add,map_smul,smul_add,
    smul_comm (cutoff w.1) r,add_assoc]

theorem variation_eq (F : Movie) (b : Coefficients) : movie (extend F b) = variation F b := by
  funext t x
  simp [movie,extend,variation,perturb]

theorem extend_off (F : Movie) (b : Coefficients) {t : ℝ} (ht : t ∉ I) (x : S) :
    extend F b (t,unit x) = vector (F t x) := by
  simp [extend,perturb,cutoff_off ht]

theorem variation_off (F : Movie) (b : Coefficients) {t : ℝ} (ht : t ∉ I) :
    variation F b t = F t := by
  funext x
  simp [variation,cutoff_off ht]

theorem variation_zero (F : Movie) : variation F 0 = F := by
  funext t x
  simp [variation,offset]

theorem offset_smooth : ContDiff ℝ ∞
    (fun w : World × Coefficients => offset w.2 w.1.1 w.1.2) := by
  have hf : ContDiff ℝ ∞ (fun w : World × Coefficients => feature w.1.2) :=
    feature_smooth.comp contDiff_fst.snd
  exact (contDiff_snd.fst.clm_apply hf).add
    (contDiff_fst.fst.smul (contDiff_snd.snd.clm_apply hf))

theorem perturb_smooth : ContDiff ℝ ∞ (fun w : World × Coefficients => perturb w.2 w.1) :=
  (cutoff_smooth.comp contDiff_fst.fst).smul (vector.contDiff.comp offset_smooth)

theorem perturb_fixed (d : Coefficients) : ContDiff ℝ ∞ (perturb d) :=
  perturb_smooth.comp (f:=fun w => (w,d)) (contDiff_id.prodMk contDiff_const)

variable {F : Movie}

theorem extend_smooth (hf : Smooth F) (w : World) (hw : w.2 ≠ 0) (d : Coefficients) :
    ContDiffAt ℝ ∞ (fun p : World × Coefficients => extend F p.2 p.1) (w,d) := by
  have h₀ : ContMDiffAt 𝓘(ℝ,World) Scene ∞ (fun y : World => (y.1,radial y.2)) w :=
    contDiffAt_fst.contMDiffAt.prodMk ((Parity.radial_at hw).comp w
      (f:=Prod.snd) contDiffAt_snd.contMDiffAt)
  have h₁ : ContDiffAt ℝ ∞ (fun y : World => vector (F y.1 (radial y.2))) w :=
    (((vector.contMDiff.comp hf) _).comp w h₀).contDiffAt
  exact (h₁.comp (w,d) (f:=Prod.fst) contDiffAt_fst).add perturb_smooth.contDiffAt

theorem ambient_smooth (hf : Smooth F) (d : Coefficients) : AmbientSmooth (extend F d) :=
  fun w hw => (extend_smooth hf w hw d).comp w (f:=fun y => (y,d))
    (contDiffAt_id.prodMk contDiffAt_const)

theorem variation_smooth (hf : Smooth F) (b : Coefficients) : Smooth (variation F b) := by
  have hh : ContMDiff Scene 𝓘(ℝ,Y) ∞ (fun z : ℝ × S => b.1 (feature z.2.val)) :=
    (b.1.contMDiff.comp feature_sphere).comp contMDiff_snd
  have h₀ : ContMDiff Scene 𝓘(ℝ,Y) ∞ (fun z : ℝ × S => offset b z.1 (unit z.2)) :=
    hh.add (contMDiff_fst.smul ((b.2.contMDiff.comp feature_sphere).comp contMDiff_snd))
  exact ContMDiff.add hf ((cutoff_smooth.contMDiff.comp contMDiff_fst).smul h₀)

def surfaces (hf : Smooth F) (z : Coefficients × ℝ) : Surface :=
  slices (variation_smooth hf z.1) z.2

theorem first (hf : Smooth F) : FirstOrder (surfaces hf) := by
  constructor
  · have hu : Continuous (fun w : (Coefficients × ℝ) × S =>
        ((w.1.2,unit w.2),w.1.1)) :=
      (continuous_fst.snd.prodMk (unit_smooth.continuous.comp continuous_snd)).prodMk
        continuous_fst.fst
    exact (hf.cont.comp (continuous_fst.snd.prodMk continuous_snd)).add
      ((cutoff_smooth.continuous.comp continuous_fst.snd).smul
        (offset_smooth.continuous.comp hu))
  intro x
  have hu : ContDiff ℝ ∞ (fun w : (Coefficients × ℝ) × P =>
      ((w.1.2,unit (param x w.2)),w.1.1)) :=
    (contDiff_fst.snd.prodMk ((Access.raw_smooth x).comp contDiff_snd)).prodMk contDiff_fst.fst
  have hs : ContDiff ℝ ∞ (fun w : (Coefficients × ℝ) × P =>
      variation F w.1.1 w.1.2 (param x w.2)) :=
    ((spatial_smooth hf x).comp (contDiff_fst.snd.prodMk contDiff_snd)).add
      ((cutoff_smooth.comp contDiff_fst.snd).smul (offset_smooth.comp hu))
  exact spatial_derivative_cont hs

theorem valid_near (hf : Allowed univ F) :
    ∀ᶠ b : Coefficients in 𝓝 0, Allowed univ (movie (extend F b)) := by
  have hu : ∀ᶠ b : Coefficients in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1, Good univ (variation F b t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply (first hf.smooth).good (t:=(0,t)) isOpen_univ
    change Good univ (variation F 0 t)
    rw [variation_zero]
    exact hf.good t
  filter_upwards [hu] with b hb
  rw [variation_eq]
  refine ⟨variation_smooth hf.smooth b,fun t => ?_⟩
  by_cases ht : t ∈ I
  · exact hb t (Ioo_subset_Icc_self ht)
  rw [variation_off _ _ ht]
  exact hf.good t

end SphereQ.Trace
end
#print axioms SphereQ.Trace.valid_near
