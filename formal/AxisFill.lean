import AxisFixed
import MovingVelocity

/-!
# Filling the square of axis parameters with the prescribed first jets

The initial model interpolates from a radial segment to a straight
approach to the moving foot. Correct both end curves by their exact
errors. Those errors vanish with first derivative at the foot.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)
abbrev Velocities := J → ℝ → Y

def direct (a : Feet) (F : Movie) (Q : ℝ → Ambient) (v : Velocities) : Curves :=
  fun i t q =>
    let b := Real.smoothTransition (3*q-1)
    (1-b) • ray Q i t q + b • (tip a F i t + (q-1) • v i t)

def errorAt (D : Curves) (K : Kit) (t : ℝ) (i : J) (q : ℝ) :=
  K.tube i (q,0) - D i t q

def fill (D : Curves) (K N : Kit) : Curves :=
  fun i t q => D i t q + (1-t) • errorAt D K 0 i q + t • errorAt D N 1 i q

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A : Curves} {v : Velocities} {i : J}

theorem direct_small (a : Feet) (F : Movie) (Q : ℝ → Ambient) (v : Velocities)
    (i : J) (t : ℝ) (hq : q ≤ 1/3) :
    direct a F Q v i t q = ray Q i t q := by
  simp [direct,Real.smoothTransition.zero_of_nonpos (by linarith : 3*q-1 ≤ 0)]

theorem direct_last (a : Feet) (F : Movie) (Q : ℝ → Ambient) (v : Velocities)
    (i : J) (t : ℝ) (hq : 2/3 ≤ q) :
    direct a F Q v i t q = tip a F i t + (q-1) • v i t := by
  simp [direct,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*q-1)]

theorem direct_deriv (a : Feet) (F : Movie) (Q : ℝ → Ambient) (v : Velocities)
    (i : J) (t : ℝ) :
    HasDerivAt (direct a F Q v i t) (v i t) 1 := by
  have h₁ := (((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const (v i t)).const_add (tip a F i t)
  apply (h₁.congr_deriv (one_smul _ _)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by norm_num : (2:ℝ)/3 < 1)] with x hx
  exact direct_last _ _ _ _ i t hx.le

theorem fill_left (A : Curves) (K N : Kit) (i : J) :
    fill A K N i 0 = fun q => K.tube i (q,0) := by
  funext q; simp [fill,errorAt]

theorem fill_right (A : Curves) (K N : Kit) (i : J) :
    fill A K N i 1 = fun q => N.tube i (q,0) := by
  funext q; simp [fill,errorAt]

theorem Setup.fill_last (h : Setup u f K g N F Q a r) (v : Velocities) (i : J) (t : ℝ) :
    fill (direct a F Q v) K N i t 1 = tip a F i t := by
  have hh (s : ℝ) : direct a F Q v i s 1 = tip a F i s := by
    rw [direct_last _ _ _ _ _ _ (by norm_num)];simp
  simp [fill,errorAt,hh,h.start_tip,h.end_tip]

theorem end_derivative (h : Valid u f K) (he : ∀ i, K.stop i = 1) (i : J) :
    HasDerivAt (fun q => K.tube i (q,0)) (K.velocity i) 1 := by
  have hs : ContDiff ℝ ∞ (fun q => K.tube i (q,0)) :=
    (h.smooth i).comp (f:=fun q => (q,0)) (contDiff_id.prodMk contDiff_const)
  rw [Kit.velocity,he i]
  exact (hs.differentiable (by simp) _).hasDerivAt

theorem Setup.fill_deriv (h : Setup u f K g N F Q a r) (hv : Approach F K N a v)
    (i : J) (t : ℝ) : deriv (fill (direct a F Q v) K N i t) 1 = v i t := by
  have h₀ := (end_derivative h.initial h.start_stop i).sub (direct_deriv a F Q v i 0)
  have h₁ := (end_derivative h.terminal h.end_stop i).sub (direct_deriv a F Q v i 1)
  have hd := ((direct_deriv a F Q v i t).add (h₀.const_smul (1-t))).add (h₁.const_smul t)
  rw [hv.start,hv.finish,sub_self,sub_self,smul_zero,smul_zero,add_zero,add_zero] at hd
  exact hd.deriv

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Setup.fill_deriv
