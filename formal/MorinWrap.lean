import MorinCylinder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# An explicit compactifying embedding away from the poles

First damp horizontal and vertical coordinates by different powers of
1 + x² + y². Then use inverse stereographic projection with radius
given by the exponential of the third coordinate. Both coordinate
changes have smooth inverses on their images.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin

variable {t : ℝ} {p q r X : Y}

theorem radius_nonneg (p : Y) : 0 ≤ radiusSq p := by unfold radiusSq; positivity
theorem den_pos (p : Y) : 0 < 1 + radiusSq p := add_pos_of_pos_of_nonneg one_pos (radius_nonneg p)
theorem radius_smooth : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop

def damp (p : Y) :=
  let s := Real.sqrt (Real.sqrt (1 + radiusSq p))
  (p.1/s,p.2.1/s,p.2.2/(1+radiusSq p))

def solve (r : ℝ) := (r+Real.sqrt (r^2+4))/2

def undamp (p : Y) : Y :=
  let s := solve (radiusSq p)
  (p.1*Real.sqrt s,p.2.1*Real.sqrt s,p.2.2*s^2)

theorem solve_pos (h : 0 ≤ t) : 0 < solve t := by unfold solve; positivity

theorem solve_root {r : ℝ} (hr : 0 < r) : solve ((r^2-1)/r) = r := by
  have hh : ((r^2-1)/r)^2+4 = ((r^2+1)/r)^2 := by field_simp;ring
  rw [solve,hh,Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem damp_radius (p : Y) :
    radiusSq (damp p) = radiusSq p / Real.sqrt (1+radiusSq p) := by
  let u := Real.sqrt (Real.sqrt (1+radiusSq p))
  have hs : u^2 = Real.sqrt (1+radiusSq p) := Real.sq_sqrt (Real.sqrt_nonneg _)
  change (p.1/u)^2+(p.2.1/u)^2 = _
  rw [div_pow,div_pow,← add_div,hs];rfl

theorem damp_smooth : ContDiff ℝ ∞ damp := by
  have h : ContDiff ℝ ∞ (fun p => 1+radiusSq p) := contDiff_const.add radius_smooth
  have h1 := h.sqrt (fun p => (den_pos p).ne')
  have h2 := h1.sqrt (fun p => (Real.sqrt_pos.mpr (den_pos p)).ne')
  have hn (p : Y) : Real.sqrt (Real.sqrt (1+radiusSq p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (den_pos p))).ne'
  exact (contDiff_fst.div h2 hn).prodMk ((contDiff_snd.fst.div h2 hn).prodMk
    (contDiff_snd.snd.div h (fun p => (den_pos p).ne')))

theorem undamp_smooth : ContDiff ℝ ∞ undamp := by
  have hs : ContDiff ℝ ∞ solve := by
    unfold solve
    exact (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
      (fun _ => by positivity))).div_const _
  have h := hs.comp radius_smooth
  have h' := h.sqrt (fun p => (solve_pos (radius_nonneg p)).ne')
  exact (contDiff_fst.mul h').prodMk ((contDiff_snd.fst.mul h').prodMk
    (contDiff_snd.snd.mul (h.pow 2)))

theorem undamp_damp (p : Y) : undamp (damp p) = p := by
  have hh := solve_root (Real.sqrt_pos.mpr (den_pos p))
  rw [Real.sq_sqrt (den_pos p).le,add_sub_cancel_left] at hh
  have hn := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (den_pos p))).ne'
  simp only [undamp,damp_radius,hh]
  simp only [damp,Real.sq_sqrt (den_pos p).le,
    div_mul_cancel₀ _ hn,div_mul_cancel₀ _ (den_pos p).ne']

def ray (p : Y) : Y :=
  let d := 1+radiusSq p
  let r := Real.exp p.2.2
  (r*(2*p.1/d),r*(2*p.2.1/d),r*((1-radiusSq p)/d))

def length (p : Y) := Real.sqrt (radiusSq p + p.2.2^2)
def unray (p : Y) : Y :=
  let r := length p
  (p.1/(r+p.2.2),p.2.1/(r+p.2.2),Real.log r)

theorem ray_smooth : ContDiff ℝ ∞ ray := by
  have he : ContDiff ℝ ∞ (fun p : Y => Real.exp p.2.2) := contDiff_snd.snd.exp
  have h : ContDiff ℝ ∞ (fun p => 1+radiusSq p) := contDiff_const.add radius_smooth
  have hn := fun p => (den_pos p).ne'
  exact (he.mul ((contDiff_const.mul contDiff_fst).div h hn)).prodMk
    ((he.mul ((contDiff_const.mul contDiff_snd.fst).div h hn)).prodMk
      (he.mul ((contDiff_const.sub radius_smooth).div h hn)))

theorem ray_length (p : Y) : length (ray p) = Real.exp p.2.2 := by
  have hn := (den_pos p).ne'
  unfold length
  rw [Real.sqrt_eq_iff_eq_sq (by unfold radiusSq; positivity) (Real.exp_pos _).le]
  simp only [radiusSq,ray]
  unfold radiusSq at hn
  field_simp
  ring

theorem ray_pos (p : Y) : length (ray p) + (ray p).2.2 = 2 * Real.exp p.2.2 / (1+radiusSq p) := by
  have hn := (den_pos p).ne'
  rw [ray_length,ray]
  dsimp only
  field_simp
  ring

theorem unray_ray (p : Y) : unray (ray p) = p := by
  have hn := (den_pos p).ne'
  have he := (Real.exp_pos p.2.2).ne'
  simp only [unray,ray_length,Real.log_exp]
  simp only [ray]
  ext <;> field_simp <;> ring

theorem unray_smooth (p : Y) : ContDiffAt ℝ ∞ unray (ray p) := by
  have hr : 0 < length (ray p) := by rw [ray_length]; exact Real.exp_pos _
  have ht : 0 < length (ray p)+(ray p).2.2 := by
    rw [ray_pos];exact div_pos (by positivity) (den_pos p)
  have hl : ContDiffAt ℝ ∞ length (ray p) :=
    (radius_smooth.contDiffAt.add (contDiffAt_snd.snd.pow 2)).sqrt (Real.sqrt_pos.mp hr).ne'
  have hd := hl.add contDiffAt_snd.snd
  exact (contDiffAt_fst.div hd ht.ne').prodMk ((contDiffAt_snd.fst.div hd ht.ne').prodMk
    (hl.log hr.ne'))

def wrap := ray ∘ damp
def decode := undamp ∘ unray

theorem wrap_smooth : ContDiff ℝ ∞ wrap := ray_smooth.comp damp_smooth

theorem decode_wrap (p : Y) : decode (wrap p) = p := by
  rw [wrap,decode,comp_apply,comp_apply,unray_ray,undamp_damp]

theorem wrap_inj : Injective wrap := LeftInverse.injective (g:=decode) decode_wrap

theorem wrap_rank (p : Y) : Injective (fderiv ℝ wrap p) := by
  have hd : ContDiffAt ℝ ∞ decode (wrap p) :=
    undamp_smooth.contDiffAt.comp _ (unray_smooth _)
  have h := fderiv_comp p (hd.differentiableAt (by simp))
    (wrap_smooth.differentiable (by simp) p)
  rw [show decode ∘ wrap = id from funext decode_wrap,fderiv_id] at h
  exact LeftInverse.injective (g:=fderiv ℝ decode (wrap p))
    (fun w => DFunLike.congr_fun h.symm w)

end SphereQ.Morin
end
