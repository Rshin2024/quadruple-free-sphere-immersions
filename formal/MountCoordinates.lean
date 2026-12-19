import TestSpheres
import SwitchSphere

/-!
# A common mounting coordinate system

The first wall coordinate is vertical. In the experiment coordinates
the wall is at height -2000. Each source foot has radius 4/100. A fixed
round disk is stretched vertically by an increasing smooth function.
The horizontal gain is 1/100 at the foot and the exact sphere radius
near the tip. Reversing a tip uses a half turn at the foot, localized
by the squared distance to a horizontal line.
-/

noncomputable section
namespace Mount
open Set Filter Topology MarkedDisks
open WallSwitch (Chart vec wall radialSq Sign)
open TestSpheres (Pt z orientation)
open scoped ContDiff

def H (i : Fin 5) := 2000 - z i ^ 3
def base (i : Fin 5) : Plane := vec (z i,z i ^ 2)
def box (X : Pt) : Pt := (X.2.2 + 2000,X.1,X.2.1)
def unbox (Y : Pt) : Pt := (Y.2.1,Y.2.2,Y.1-2000)

@[simp] theorem unbox_box (X : Pt) : unbox (box X) = X := by simp [box,unbox]
@[simp] theorem box_unbox (X : Pt) : box (unbox X) = X := by simp [box,unbox]

theorem box_chart : Chart box := Chart.of_inverse (r := unbox)
  (by unfold box; fun_prop) (by unfold unbox; fun_prop) unbox_box

theorem H_bounds (i : Fin 5) : 1875 ≤ H i ∧ H i ≤ 1999 := by
  unfold H
  constructor <;> linarith [(TestSpheres.z_pow i).2.1,(TestSpheres.center_bounds i).2.2]

def rangeR (R : ℝ) := R ∈ Icc (1/100 : ℝ) 130

theorem rangeR.pos {R : ℝ} (h : rangeR R) : 0 < R := by linarith [h.1]

def gate := MarkedRound.step 2 5
def height (i : Fin 5) (R x : ℝ) := R*x + (H i - 9*R) * gate x
def gain (R x : ℝ) := 1/100 + (R-1/100)*gate x

theorem gate_smooth : ContDiff ℝ ∞ gate := MarkedRound.step_smooth _ _
theorem gate_range (x : ℝ) : 0 ≤ gate x ∧ gate x ≤ 1 := MarkedRound.step_range _ _ _
theorem gate_before {x : ℝ} (hx : x ≤ 2) : gate x = 0 :=
  WallSwitch.step_zero (by norm_num) hx
theorem gate_after {x : ℝ} (hx : 5 ≤ x) : gate x = 1 :=
  WallSwitch.step_one (by norm_num) hx

variable {R x : ℝ} {Z : Pt}

theorem gain_bounds (h : rangeR R) (x : ℝ) : 1/100 ≤ gain R x ∧ gain R x ≤ R := by
  unfold gain
  have hk := sub_nonneg.mpr h.1
  exact ⟨by linarith [mul_nonneg hk (gate_range x).1],
    by linarith [mul_le_mul_of_nonneg_left (gate_range x).2 hk]⟩

theorem height_smooth (i : Fin 5) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => height i p.1 p.2) := by
  have hg := gate_smooth
  unfold height
  fun_prop

theorem gain_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gain p.1 p.2) := by
  have hg := gate_smooth
  unfold gain
  fun_prop

theorem height_slice (i : Fin 5) (R : ℝ) : ContDiff ℝ ∞ (height i R) :=
  (height_smooth i).comp (f := fun x => (R,x)) (contDiff_const.prodMk contDiff_id)

theorem height_speed (h : rangeR R) (i : Fin 5) (x : ℝ) : 0 < deriv (height i R) x := by
  have hm : Monotone gate := MarkedRound.step_monotone (by norm_num)
  have hd := ((hasDerivAt_id' x).const_mul R).add
    (((gate_smooth.differentiable (by simp) x).hasDerivAt).const_mul (H i - 9*R))
  have he : deriv (height i R) x = R * 1 + (H i - 9*R) * deriv gate x := hd.deriv
  rw [he,mul_one]
  exact add_pos_of_pos_of_nonneg h.pos (mul_nonneg (by linarith [(H_bounds i).1,h.2])
    hm.deriv_nonneg)

theorem height_strict (h : rangeR R) (i : Fin 5) : StrictMono (height i R) :=
  strictMono_of_deriv_pos (height_speed h i)

theorem height_low (hx : x ≤ 2) (i : Fin 5) (R : ℝ) : height i R x = R*x := by
  simp [height,gate_before hx]
theorem height_high (hx : 5 ≤ x) (i : Fin 5) (R : ℝ) :
    height i R x = H i + R * (x-9) := by
  rw [height,gate_after hx]
  ring
theorem height_range (h : rangeR R) (i : Fin 5) (hx : x ∈ Icc (0 : ℝ) 10) :
    0 ≤ height i R x ∧ height i R x ≤ H i + R := by
  have h0 := (height_strict h i).monotone hx.1
  have h1 := (height_strict h i).monotone hx.2
  rw [height_low (by norm_num : (0:ℝ) ≤ 2)] at h0
  rw [height_high (by norm_num : (5:ℝ) ≤ 10)] at h1
  constructor <;> linarith

def expand (R : ℝ) (Z : Pt) : Pt := (Z.1,gain R Z.1 * Z.2.1,gain R Z.1 * Z.2.2)
def lift (i : Fin 5) (R : ℝ) (Z : Pt) : Pt := (height i R Z.1,Z.2)
def warp (i : Fin 5) (R : ℝ) := lift i R ∘ expand R

theorem expand_smooth : ContDiff ℝ ∞ (fun p : ℝ × Pt => expand p.1 p.2) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × Pt => gain p.1 p.2.1) :=
    gain_smooth.comp (f := fun p : ℝ × Pt => (p.1,p.2.1)) (contDiff_fst.prodMk contDiff_snd.fst)
  exact contDiff_snd.fst.prodMk ((hg.mul contDiff_snd.snd.fst).prodMk
    (hg.mul contDiff_snd.snd.snd))

theorem warp_smooth (i : Fin 5) : ContDiff ℝ ∞ (fun p : ℝ × Pt => warp i p.1 p.2) := by
  have hh : ContDiff ℝ ∞ (fun p : ℝ × Pt => height i p.1 p.2.1) :=
    (height_smooth i).comp (f := fun p : ℝ × Pt => (p.1,p.2.1))
      (contDiff_fst.prodMk contDiff_snd.fst)
  exact hh.prodMk expand_smooth.snd

theorem expand_chart (h : rangeR R) : Chart (expand R) := by
  have hn (x : ℝ) : gain R x ≠ 0 := by linarith [(gain_bounds h x).1]
  have hg : ContDiff ℝ ∞ (fun Z : Pt => gain R Z.1) :=
    gain_smooth.comp (f := fun Z : Pt => (R,Z.1)) (contDiff_const.prodMk contDiff_fst)
  apply Chart.of_inverse (r := fun Z : Pt => (Z.1,Z.2.1/gain R Z.1,Z.2.2/gain R Z.1))
    (expand_smooth.comp (f := fun Z => (R,Z)) (contDiff_const.prodMk contDiff_id))
  · exact contDiff_fst.prodMk ((contDiff_snd.fst.div hg (fun Z => hn Z.1)).prodMk
      (contDiff_snd.snd.div hg (fun Z => hn Z.1)))
  · intro Z
    simp [expand,hn]

theorem lift_chart (h : rangeR R) (i : Fin 5) : Chart (lift i R) := by
  have hs := height_slice i R
  refine ⟨(hs.comp contDiff_fst).prodMk contDiff_snd,?_,?_⟩
  · intro Z W he
    have he2 := congrArg Prod.snd he
    exact Prod.ext ((height_strict h i).injective (congrArg Prod.fst he)) he2
  · intro Z
    have hd := ((hs.differentiable (by simp) Z.1).hasFDerivAt.comp Z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := Z))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := Z))
    change Function.Injective (fderiv ℝ (fun z : Pt => ((height i R ∘ Prod.fst) z,z.2)) Z)
    rw [hd.fderiv]
    intro U V he
    have he1 : fderiv ℝ (height i R) Z.1 U.1 = fderiv ℝ (height i R) Z.1 V.1 :=
      congrArg Prod.fst he
    rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at he1
    have he2 := congrArg Prod.snd he
    exact Prod.ext (mul_left_cancel₀ (height_speed h i Z.1).ne' he1) he2

theorem warp_chart (h : rangeR R) (i : Fin 5) : Chart (warp i R) :=
  (lift_chart h i).comp (expand_chart h)

end Mount
