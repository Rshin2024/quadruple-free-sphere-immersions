import ReadData
import Convert
import Pass

/-!
# Recovering the geometric side at an interior test wall

The measured exterior ray and the ascending access path increase the
same defining function. Its differential annihilates the tangent plane,
so these vectors have normal components of the same sign. We compare
that sign with the oriented single-sheet chart used by the wall switch.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Insertion
open Attachments (polar pressure twist Side)
open WallSwitch (Wall Ambient patch branch normal transverse)
open Mount (e₁ e₂)
open TestSpheres (orientation det)

def hand (y : S) (β : Bool) := orientation β * orientation (twist y)

theorem hand_sign (y : S) (β : Bool) : WallSwitch.Sign (hand y β) := by
  unfold hand
  rcases Mount.orient β with h|h <;> rcases Mount.orient (twist y) with k|k <;>
    norm_num [h,k,WallSwitch.Sign]

theorem hand_not (y : S) (β : Bool) : hand y (!β) = -hand y β := by
  unfold hand
  cases β <;> cases twist y <;> norm_num [orientation]

theorem sign_transfer {a b c d : ℝ} (hab : 0 < a*b) (hcb : 0 < c*b) (hcd : 0 < c*d) :
    0 < a*d := by
  apply (mul_pos_iff_of_pos_right hcb).mp
  rw [show a*d*(c*b) = a*b*(c*d) by ring]
  exact mul_pos hab hcd

variable {u : U} {f : Map} {C : Ambient} {y : S} {L : ℝ}
    {β : Bool} {R V : Y}

def comp1 (C : Ambient) (f : Map) (y : S) (v : Y) :=
  (fderiv ℝ C.toLocal (f y) v).1

theorem wall_expand (h : Wall f y u C L) (hf : Imm f) (v : Y) :
    v = comp1 C f y v • normal (branch f y) 0 +
      fderiv ℝ (branch f y) 0 (transverse (fderiv ℝ C.toLocal (f y) v)) := by
  let W : Mount.Window f y u := ⟨C,L,false,h⟩
  have he := fderiv_comp (f y) (C.smooth.differentiable (by simp) (C.toLocal (f y)))
    (C.inverse_smooth.differentiable (by simp) (f y))
  have heq : C.toLocal (f y) = 0 := by rw [← h.center,C.left]
  rw [C.right.id,fderiv_id,heq] at he
  have hv : v = fderiv ℝ W.C.toWorld 0 (fderiv ℝ C.toLocal (f y) v) :=
    DFunLike.congr_fun he v
  exact hv.trans ((W.frame_derivative hf _).trans (add_comm _ _))

theorem wall_orientation (h : Wall f y u C L) (hf : Imm f)
    (hs : Side f (patch y) 0 (-R) β) : 0 < hand y β * comp1 C f y R := by
  let N := normal (branch f y) 0
  let A := fderiv ℝ (branch f y) 0
  let Q := det N (A e₁) (A e₂)
  have hq : 0 < Q := by
    unfold Q
    rw [Mount.det_cross]
    exact WallSwitch.normal_pos (WallSwitch.branch_rank hf y)
  have hd : pressure f (patch y) 0 (-R) = -comp1 C f y R * Q := by
    unfold pressure
    conv_lhs => rw [wall_expand h hf R]
    exact Convert.det_decomposition A N _ _
  have h₁ := Attachments.polar_patch y 0
  unfold Side at hs
  rw [hd] at hs
  have h₂ : 0 < orientation β * comp1 C f y R * polar (patch y) 0 :=
    (mul_pos_iff_of_pos_right hq).mp (by linarith)
  have h₃ := sign_transfer h₂ h₁ (show 0 < orientation (twist y) * orientation (twist y) by
    rw [(TestSpheres.orientation_sign _).sq]; exact one_pos)
  unfold hand
  linarith


theorem rise_side (h : Wall f y u C L) (hf : Imm f) (hs : Side f (patch y) 0 (-R) β)
    {φ : Y → ℝ} (hd : DifferentiableAt ℝ φ (f y))
    (hz : ∀ᶠ p in 𝓝 0, φ (f (patch y p)) = 0)
    (hr : 0 < fderiv ℝ φ (f y) R) (hv : 0 < fderiv ℝ φ (f y) V) :
    0 < hand y β * comp1 C f y V := by
  let D := fderiv ℝ φ (f y)
  let N := normal (branch f y) 0
  have ht (p : P) : D (fderiv ℝ (branch f y) 0 p) = 0 := by
    have he : branch f y 0 = f y := by simp [branch]
    have hφ : HasFDerivAt φ D (branch f y 0) := by rw [he]; exact hd.hasFDerivAt
    have hh := hφ.comp 0 ((WallSwitch.branch_smooth hf y).differentiable (by simp) 0).hasFDerivAt
    have h₀ := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : P)).congr_of_eventuallyEq
      (show φ ∘ branch f y =ᶠ[𝓝 0] (fun _ => 0) from hz)
    exact DFunLike.congr_fun (hh.unique h₀) p
  have he (v : Y) : D v = D N * comp1 C f y v := by
    conv_lhs => rw [wall_expand h hf v,map_add,map_smul,ht,add_zero,smul_eq_mul]
    exact mul_comm _ _
  exact sign_transfer (wall_orientation h hf hs)
    (show 0 < D N * comp1 C f y R by rw [← he]; exact hr)
    (show 0 < D N * comp1 C f y V by rw [← he]; exact hv)

theorem transfer_radial {f₀ : Map} {x : S} (W : Mount.Window f₀ x u)
    (hf : Imm f) {j : Fin 5} {p : P} (he : y = W.source j p)
    (hs : 0 < orientation β * pressure f (W.source j) p R) :
    Side f (patch y) 0 (-R) (xor (twist x) β) := by
  have hh := Convert.source_polar W j p
  have hn := (mul_ne_zero_iff.mp hh.ne').2
  have hp : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (patch y) := by
    rw [Attachments.patch_eq_param]
    exact param_smooth _
  have hpn := (mul_ne_zero_iff.mp (Attachments.polar_patch y 0).ne').2
  apply (Attachments.side_invariant hf hp (W.source_smooth j) hpn hn
    ((WallSwitch.patch_zero y).trans he)).mpr
  have hneg : pressure f (W.source j) p (-R) = -pressure f (W.source j) p R := by
    simp only [pressure,det,Prod.fst_neg,Prod.snd_neg]
    ring
  have hxor : orientation (xor (twist x) β) = orientation (twist x) * orientation β := by
    cases twist x <;> cases β <;> norm_num [orientation]
  unfold Side
  rw [hneg,hxor]
  linarith [mul_pos hh hs]

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.rise_side
