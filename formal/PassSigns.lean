import PassOrientation
import OrientationAtlas

/-!
# The signs read in the orientation of the source sphere

The same chart bit is applied to all four positions. The two endpoint
kits differ only at the selected ordinary sign, irrespective of the
orientation of the sphere chart.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments.Pass
open Tubes (J Section Width)
open Sleeves (Straight Euclidean Port)
open WallSwitch (Sign Ambient Wall)

variable {u : U} {L e c η q : ℝ} {f : Map} {C : Ambient} {x : S}
    {k : WallSwitch.Signs} {i : Fin 3} {j : J} {p : P} {z : Section}

open WallSwitch (poleSign)
open TestSpheres (orientation)

theorem sign_of_pole (ha : Sign e) (hk : WallSwitch.Good k) (j : J) :
    Sign (poleSign e k j) := by
  cases j using Fin.cases with
  | zero => exact ha
  | succ i => exact hk i

theorem sign_product {p v s : ℝ} {b : Bool} (hp : 0 < orientation b * p)
    (hv : 0 < v) (hs : Sign s) :
    0 < -orientation (xor b (decide (s < 0))) * (v * -s) * p := by
  have hh := mul_pos hv hp
  cases b <;> rcases hs with rfl|rfl <;> norm_num [orientation] at hh ⊢ <;> linarith

theorem signed (H : Wall f x u C L) (hf : Imm f) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) : Signed f (kit C x L ha k) j (xor (twist x) (decide (poleSign e k j < 0))) := by
  let R : Mount.Window f x u := ⟨C,L,false,H⟩
  have hV : 0 < Mount.volume (fderiv ℝ C.toWorld (basePt L j)) :=
    R.volume_positive hf _
  have hh := pressure_eq H ha hk j
  unfold Signed
  rw [hh,polar_slot]
  exact sign_product (polar_patch x _) hV (sign_of_pole ha hk j)

theorem bits (H : Wall f x u C L) (hf : Imm f) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) : (kit C x L ha k).bits f j =
      xor (twist x) (decide (poleSign e k j < 0)) := (signed H hf ha hk j).eq

theorem bits_first (H : Wall f x u C L) (hf : Imm f) (ha : Sign e)
    (hk : WallSwitch.Good k) :
    (kit C x L ha k).bits f 0 = xor (twist x) (decide (e < 0)) := bits H hf ha hk 0

theorem bits_next (H : Wall f x u C L) (hf : Imm f) (ha : Sign e)
    (hk : WallSwitch.Good k) (i : Fin 3) :
    (kit C x L ha k).bits f i.succ = xor (twist x) (decide (k i < 0)) :=
  bits H hf ha hk i.succ

theorem opposite (H : Wall f x u C L) (hf : Imm f) (ha : Sign e)
    (hk : WallSwitch.Good k) (hb : Sign (-e)) :
    (kit C x L hb k).bits f 0 = !(kit C x L ha k).bits f 0 ∧
    ∀ i : Fin 3, (kit C x L hb k).bits f i.succ = (kit C x L ha k).bits f i.succ := by
  refine ⟨?_,fun i => (bits_next H hf hb hk i).trans (bits_next H hf ha hk i).symm⟩
  rw [bits_first H hf hb hk,bits_first H hf ha hk]
  rcases ha with rfl|rfl <;> cases twist x <;> norm_num

end SphereQ.Attachments.Pass
end
#print axioms SphereQ.Attachments.Pass.signed
