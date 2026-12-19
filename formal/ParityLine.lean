import ParitySmooth

/-!
# Linearization of a preimage in radial coordinates

The derivative of the squared radius equation controls the radial
variation. The two coordinate derivatives of the normalized point then
detect the entire remaining variation.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops
open GP (tangent traceIn trace_smooth)

def line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) (s : ℝ) :=
  x + s • v

@[simp] theorem line_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x v : X) : line x v 0 = x := by simp [line]

theorem line_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) :
    ContDiff ℝ ∞ (line x v) := by unfold line;fun_prop

theorem line_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) (s : ℝ) :
    HasDerivAt (line x v) v s :=
  (((hasDerivAt_id' s).smul_const v).const_add x).congr_deriv (one_smul _ _)

variable {p v : V} {t a : ℝ} {F : Movie} {y w : Y}

theorem radius_deriv (hp : ‖p‖ = 1)
    (hh : HasDerivAt (fun s => ‖line p v s‖^2 - 1) 0 0) :
    HasDerivAt (fun s => ‖line p v s‖) 0 0 := by
  have hn : line p v 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [line_zero,hp]; exact one_ne_zero)
  have hs := ((line_smooth p v).contDiffAt.norm ℝ hn).differentiableAt (by simp)
  have hd := hs.hasDerivAt
  have hr := ((hd.pow 2).sub_const 1).unique hh
  apply hd.congr_deriv
  simpa [hp] using hr

def localPoint (p v : V) (s : ℝ) :=
  chartAt P (radial p) (radial (line p v s))

theorem localPoint_zero (p v : V) : localPoint p v 0 = 0 := by
  rw [localPoint,line_zero];exact center_zero _

theorem localPoint_smooth (hp : p ≠ 0) (v : V) : ContDiffAt ℝ ∞ (localPoint p v) 0 := by
  have hh := (radial_at hp).comp_of_eq ((line_smooth p v).contMDiff 0) (line_zero _ _)
  have hr : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt P (radial p))
      (chartAt P (radial p)).source := contMDiffOn_chart
  have hn : (chartAt P (radial p)).source ∈ 𝓝 (radial (line p v 0)) := by
    rw [line_zero]
    exact (chartAt P _).open_source.mem_nhds (mem_chart_source _ _)
  exact ((hr.contMDiffAt hn).comp (0:ℝ) hh).contDiffAt

theorem localPoint_germ (hp : p ≠ 0) (v : V) :
    ∀ᶠ s in 𝓝 (0:ℝ), param (radial p) (localPoint p v s) = radial (line p v s) := by
  have ht : Tendsto (fun s => radial (line p v s)) (𝓝 0) (𝓝 (radial p)) :=
    (radial_at hp).continuousAt.tendsto.comp
      (by simpa using (line_smooth p v).continuous.tendsto 0)
  filter_upwards [ht.eventually_mem ((chartAt P _).open_source.mem_nhds
    (mem_chart_source P (radial p)))] with s hs
  exact (chartAt P _).left_inv hs

theorem detect (hp : ‖p‖ = 1)
    (hh : HasDerivAt (fun s => ‖line p v s‖^2 - 1) 0 0)
    (hz : deriv (localPoint p v) 0 = 0) : v = 0 := by
  have hn : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have hs : ContDiff ℝ ∞ (unit ∘ param (radial p)) :=
    (unit_smooth.comp (param_smooth _)).contDiff
  have hq := ((localPoint_smooth hn v).differentiableAt (by simp)).hasDerivAt
  have hd := ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hq)
  rw [hz,map_zero] at hd
  have h₁ := (radius_deriv hp hh).smul hd
  have he : line p v =ᶠ[𝓝 0] fun s => ‖line p v s‖ •
      (unit ∘ param (radial p) ∘ localPoint p v) s := by
    filter_upwards [localPoint_germ hn v,((line_smooth p v).continuous.tendsto 0).eventually
      (eventually_ne_nhds (show line p v 0 ≠ 0 by rwa [line_zero]))] with s hl hs'
    simp only [comp_apply,hl,radial_val hs',smul_inv_smul₀ (norm_ne_zero_iff.mpr hs')]
  simpa using (line_deriv p v 0).unique (h₁.congr_of_eventuallyEq he)

end SphereQ.Parity
end
#print axioms SphereQ.Parity.detect
