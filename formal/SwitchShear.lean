import SwitchRotation

/-!
# Returning an embedded stem to the same wall

Three ambient shears, each inverted by subtraction. The first sets the
pole position and displaces the far segment towards the prescribed side.
The second turns the far segment. The third brings it down normally to
the foot. Inside the reserved ball and near the foot the shears combine
to rigid motions. Elsewhere cross-sections can be deformed.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open MarkedRound (step step_smooth step_range)

variable {L k s u q v : ℝ}

def slide (L s q : ℝ) := mix (step L (2*L) q) s L

def push (L k s q : ℝ) := mix (step (4*L) (5*L) q) (slide L s q) (k*(11*L-q))

def bend (L k g : ℝ) := step (2*L) (3*L) (k*g) * (k*g-4*L)

def drop (L k h : ℝ) := step (5*L) (6*L) h * (k*(h-3*L))

def shear (L k s : ℝ) (Z : Pt) : Pt :=
  let g := Z.1 + push L k s Z.2.1
  let h := Z.2.1 + bend L k g
  (g - drop L k h,h,Z.2.2)

def unshear (L k s : ℝ) (X : Pt) : Pt :=
  let g := X.1 + drop L k X.2.1
  let f := X.2.1 - bend L k g
  (g - push L k s f, f, X.2.2)

@[simp] theorem unshear_shear (L k s : ℝ) (Z : Pt) :
    unshear L k s (shear L k s Z) = Z := by simp [unshear,shear]

theorem slide_smooth (L : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => slide L p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => step L (2*L) p.2) :=
    (step_smooth _ _).comp contDiff_snd
  exact ((contDiff_const.sub h).mul contDiff_fst).add (h.mul contDiff_const)

theorem push_smooth (L k : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => push L k p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => step (4*L) (5*L) p.2) :=
    (step_smooth _ _).comp contDiff_snd
  exact ((contDiff_const.sub h).mul (slide_smooth L)).add
    (h.mul (contDiff_const.mul (contDiff_const.sub contDiff_snd)))

theorem bend_smooth (L k : ℝ) : ContDiff ℝ ∞ (bend L k) :=
  ((step_smooth _ _).comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem drop_smooth (L k : ℝ) : ContDiff ℝ ∞ (drop L k) :=
  (step_smooth _ _).mul (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem shear_smooth (L k : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × Pt => shear L k p.1 p.2) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × Pt => p.2.1 + push L k p.1 p.2.2.1) :=
    contDiff_snd.fst.add ((push_smooth L k).comp (contDiff_fst.prodMk contDiff_snd.snd.fst))
  have hh := contDiff_snd.snd.fst.add ((bend_smooth L k).comp hg)
  exact (hg.sub ((drop_smooth L k).comp hh)).prodMk (hh.prodMk contDiff_snd.snd.snd)

theorem unshear_smooth (L k s : ℝ) : ContDiff ℝ ∞ (unshear L k s) := by
  have hg : ContDiff ℝ ∞ (fun p : Pt => p.1 + drop L k p.2.1) :=
    contDiff_fst.add ((drop_smooth L k).comp contDiff_snd.fst)
  have hf := contDiff_snd.fst.sub ((bend_smooth L k).comp hg)
  exact (hg.sub ((push_smooth L k).comp (contDiff_const.prodMk hf))).prodMk
    (hf.prodMk contDiff_snd.snd)

theorem shear_chart (L k s : ℝ) : Chart (shear L k s) :=
  Chart.of_inverse ((shear_smooth L k).comp (contDiff_const.prodMk contDiff_id))
    (unshear_smooth L k s) (unshear_shear L k s)

theorem mix_bounds {x y u v t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc x y) (hv : v ∈ Icc x y) : mix t u v ∈ Icc x y := by
  have ht' := sub_nonneg.mpr ht.2
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu.1 ht', mul_le_mul_of_nonneg_left hv.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hu.2 ht', mul_le_mul_of_nonneg_left hv.2 ht.1]

theorem slide_bound (hs : |s| ≤ L) (q : ℝ) : |slide L s q| ≤ L :=
  abs_le.mpr (mix_bounds (step_range _ _ _) (abs_le.mp hs)
    ⟨neg_le_self (le_trans (abs_nonneg s) hs),le_rfl⟩)

theorem slide_first (hL : 0 < L) (hq : q ≤ L) (s : ℝ) : slide L s q = s := by
  simp [slide,mix,step_zero (by linarith : L < 2*L) hq]

theorem slide_last (hL : 0 < L) (hq : 2*L ≤ q) (s : ℝ) : slide L s q = L := by
  simp [slide,mix,step_one (by linarith : L < 2*L) hq]

theorem push_first (hL : 0 < L) (hq : q ≤ 4*L) (k s : ℝ) :
    push L k s q = slide L s q := by
  simp [push,mix,step_zero (by linarith : 4*L < 5*L) hq]

theorem push_last (hL : 0 < L) (hq : 5*L ≤ q) (k s : ℝ) :
    push L k s q = k*(11*L-q) := by
  simp [push,mix,step_one (by linarith : 4*L < 5*L) hq]

theorem shear_first (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L) (hq : q ≤ 4*L) (v : ℝ) :
    shear L k s (u,q,v) = (u + slide L s q,q,v) := by
  have hg : k*(u + slide L s q) ≤ 2*L := by
    apply (le_abs_self _).trans
    rw [hk.abs]
    linarith [abs_add_le u (slide L s q), slide_bound hs q]
  simp [shear,push_first hL hq,bend,step_zero (by linarith : 2*L < 3*L) hg,
    drop,step_zero (by linarith : 5*L < 6*L) (by linarith : q ≤ 5*L)]

theorem shear_front (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L) (hq : q ≤ L) (v : ℝ) :
    shear L k s (u,q,v) = (u+s,q,v) := by
  rw [shear_first hL hk hs hu (by linarith),slide_first hL hq]

theorem shear_last (hL : 0 < L) (hk : Sign k) (hu : |u| ≤ L/5)
    (hq : q ∈ Icc (5*L) (7*L)) (s v : ℝ) :
    shear L k s (u,q,v) = (k*(7*L-q),7*L + k*u,v) := by
  have hg : 3*L ≤ k*(u + k*(11*L-q)) := by
    rw [mul_add,hk.mul]
    linarith [hq.2,(abs_le.mp ((hk.abs u).trans_le hu)).1]
  have hh : q + bend L k (u + k*(11*L-q)) = 7*L + k*u := by
    rw [bend,step_one (by linarith) hg,mul_add k u,hk.mul]
    ring
  have hd : drop L k (7*L + k*u) = k*(4*L) + u := by
    rw [drop,step_one (by linarith) (by linarith [(abs_le.mp ((hk.abs u).trans_le hu)).1]),one_mul]
    linear_combination u * hk.sq
  simp only [shear,push_last hL hq.1,hh,hd]
  congr 1
  ring

end WallSwitch
end
