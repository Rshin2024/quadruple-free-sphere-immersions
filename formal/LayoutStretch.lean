import PlacementClass
import LayoutProfile

/-!
# Changing the stop coordinate

The new interval is shorter. A monotone change of speed leaves a
neighborhood of the assembly unchanged and is a translation near
the moving end. The physical curve and the transverse coordinates
are preserved.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small)
open MarkedRound (step step_smooth step_monotone step_range)
open MarkedProfile (mix)

def speedup (d e q : ℝ) := q + (d-e) * step (e/3) (2*e/3) q

def lift (d e : ℝ) (z : Section) : Section := (speedup d e z.1,z.2)

def Kit.recut (K : Kit) (e : Width) : Kit :=
  { K with stop := e, tube := fun i => K.tube i ∘ lift (K.stop i) (e i) }

variable {d e q : ℝ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem speedup_smooth (d e : ℝ) : ContDiff ℝ ∞ (speedup d e) :=
  contDiff_id.add (contDiff_const.mul (step_smooth _ _))

theorem lift_smooth (d e : ℝ) : ContDiff ℝ ∞ (lift d e) :=
  ((speedup_smooth _ _).comp contDiff_fst).prodMk contDiff_snd

theorem vary_lift {b : X → ℝ} {z : X → Section} (d : ℝ)
    (hb : ContDiff ℝ ∞ b) (hz : ContDiff ℝ ∞ z) (hp : ∀ x, 0 < b x) :
    ContDiff ℝ ∞ (fun x => lift d (b x) (z x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := Tubes.Vary.step_at (hb.div_const 3).contDiffAt
    ((contDiff_const (c:=(2:ℝ))).mul hb |>.div_const 3).contDiffAt hz.fst.contDiffAt
    (p:=x) (by linarith [hp x])
  exact (hz.fst.contDiffAt.add
    ((contDiffAt_const.sub hb.contDiffAt).mul h)).prodMk hz.snd.contDiffAt

theorem speedup_early (d : ℝ) (h : 0 < e) (hq : q ≤ e/3) : speedup d e q = q := by
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
    (show 0 ≤ 2*e/3-e/3 by linarith)
  simp [speedup,step,Real.smoothTransition.zero_of_nonpos hn]

theorem speedup_end (d : ℝ) (h : 0 < e) : speedup d e e = d := by
  have h1 : 1 ≤ (e-e/3)/(2*e/3-e/3) := (one_le_div (by linarith)).mpr (by linarith)
  rw [speedup,step,Real.smoothTransition.one_of_one_le h1]
  ring

theorem speedup_ge (h : e ≤ d) (q : ℝ) : q ≤ speedup d e q :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (step_range _ _ _).1)

theorem speedup_mono (h : 0 < e) (hd : e ≤ d) : StrictMono (speedup d e) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left
    (step_monotone (by linarith : e/3 < 2*e/3) hab.le) (sub_nonneg.mpr hd))

theorem speedup_le (h : 0 < e) (hd : e ≤ d) (hq : q ≤ e) : speedup d e q ≤ d :=
  (speedup_mono h hd).monotone hq |>.trans_eq (speedup_end d h)

theorem speedup_pos (h : 0 < e) (hd : e ≤ d) (q : ℝ) : 0 < deriv (speedup d e) q := by
  have hs := ((step_smooth (e/3) (2*e/3)).differentiable (by simp) q).hasDerivAt
  have hh := (step_monotone (by linarith : e/3 < 2*e/3)).deriv_nonneg (x:=q)
  rw [show deriv (speedup d e) q = _ from
    ((hasDerivAt_id' q).add (hs.const_mul (d-e))).deriv]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hd) hh)

theorem lift_rank (hp : 0 < e) (hd : e ≤ d) (z : Section) :
    Injective (fderiv ℝ (lift d e) z) := by
  have ht := ((speedup_smooth d e).differentiable (by simp) z.1).hasDerivAt
  have h := (ht.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜:=ℝ) (p:=z))).prodMk
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=z))
  change Injective (fderiv ℝ (fun x : Section => ((speedup d e ∘ Prod.fst) x,x.2)) z)
  rw [h.fderiv]
  intro a b ha
  have he : a.1 * deriv (speedup d e) z.1 = b.1 * deriv (speedup d e) z.1 :=
    congrArg Prod.fst ha
  exact Prod.ext (mul_right_cancel₀ (speedup_pos hp hd _).ne' he) (by have e := congrArg Prod.snd ha; exact e)

theorem lift_identity (d : ℝ) : lift d d = id := by
  funext z; simp [lift,speedup]

@[simp] theorem Kit.recut_same (K : Kit) : K.recut K.stop = K := by
  simp [Kit.recut,lift_identity]

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.lift_rank
