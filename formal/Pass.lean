import PassSigns

/-!
# The change of chamber on stable insertion classes

The selected ordinary position is zero. Its sign changes from positive
to negative when traveling from the positive normal side of the given
sheet to the negative side. The other three signs, including the bubble,
may be prescribed independently. The maps on the sphere are identified
pointwise in PassMatch.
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

open TestSpheres (orientation)

def assignment (x : S) (s : Fin 3 → Bool) : WallSwitch.Signs :=
  fun i => orientation (xor (twist x) (s i))

theorem orientation_sign (a : Bool) : Sign (orientation a) := by
  cases a <;> simp [orientation,Sign]

theorem assignment_good (x : S) (s : Fin 3 → Bool) : WallSwitch.Good (assignment x s) :=
  fun _ => orientation_sign _

theorem orientation_eval (a b : Bool) :
    xor a (decide (orientation (xor a b) < 0)) = b := by
  cases a <;> cases b <;> norm_num [orientation]

def system (C : Ambient) (x : S) (L : ℝ) (s : Fin 3 → Bool) (b : Bool) :=
  kit C x L (orientation_sign (xor (twist x) b)) (assignment x s)

def positiveNormal (f : Map) (x : S) : Y :=
  orientation (twist x) • WallSwitch.normal (WallSwitch.branch f x) 0

theorem center (H : Wall f x u C L) (s : Fin 3 → Bool) (b : Bool) :
    (system C x L s b).center = f x + (orientation b * L) • positiveNormal f x := by
  rw [system,center_normal H,positiveNormal,smul_smul]
  have h : orientation (xor (twist x) b) * L = orientation b * L * orientation (twist x) := by
    cases twist x <;> cases b <;> simp [orientation]
  rw [h]

theorem physical_bits (H : Wall f x u C L) (hf : Imm f) (s : Fin 3 → Bool) (b : Bool) :
    (system C x L s b).bits f 0 = b ∧
    ∀ i : Fin 3, (system C x L s b).bits f i.succ = s i := by
  unfold system
  have h := assignment_good x s
  exact ⟨(bits_first H hf _ h).trans (orientation_eval _ _),fun i =>
    (bits_next H hf _ h i).trans (orientation_eval _ _)⟩

theorem pass (H : Wall f x u C L) (hf : Good u f) (hu : IsOpen u) (s : Fin 3 → Bool)
    {a b : Classes u}
    (h0 : Represents u f (system C x L s false) (seam L) a)
    (h1 : Represents u f (system C x L s true) (seam L) b) : a = b := by
  let k := assignment x s
  have hk := assignment_good x s
  have h : ∀ b, system C x L s b =
      kit C x L (orientation_sign (xor (twist x) b)) k := fun _ => rfl
  rw [h] at h0 h1
  cases e : twist x with
  | false =>
    have h₀ : kit C x L (orientation_sign (xor (twist x) false)) k =
        kit C x L (e:=1) (Or.inr rfl) k := by rw [e];rfl
    have h₁ : kit C x L (orientation_sign (xor (twist x) true)) k =
        kit C x L (e:= -1) (Or.inl rfl) k := by rw [e];rfl
    rw [h₀] at h0
    rw [h₁] at h1
    exact same_class H hk hf hu h0 h1
  | true =>
    have h₀ : kit C x L (orientation_sign (xor (twist x) false)) k =
        kit C x L (e:= -1) (Or.inl rfl) k := by rw [e];rfl
    have h₁ : kit C x L (orientation_sign (xor (twist x) true)) k =
        kit C x L (e:=1) (Or.inr rfl) k := by rw [e];rfl
    rw [h₀] at h0
    rw [h₁] at h1
    exact (same_class H hk hf hu h1 h0).symm

theorem both_sides (H : Wall f x u C L) (hf : Good u f) (hu : IsOpen u) (s : Fin 3 → Bool) :
    ∃ a : Classes u, ∀ b : Bool, let K := system C x L s b
      Valid u f K ∧ Fits K (seam L) ∧ Sized u f K (seam L) L ∧
      K.center = f x + (orientation b * L) • positiveNormal f x ∧
      K.bits f 0 = b ∧ (∀ i : Fin 3, K.bits f i.succ = s i) ∧
      Represents u f K (seam L) a := by
  have hv (b : Bool) : Valid u f (system C x L s b) :=
    valid H (orientation_sign _) (assignment_good _ _)
  have hs (b : Bool) : Sized u f (system C x L s b) (seam L) L :=
    sized H (orientation_sign _) (assignment_good _ _)
  obtain ⟨a,ha⟩ := (hv false).represents hf hu (hs false).fits
  obtain ⟨b,hb⟩ := (hv true).represents hf hu (hs true).fits
  have he := pass H hf hu s ha hb
  subst b
  refine ⟨a,fun j => ⟨hv j,(hs j).fits,hs j,center H s j,(physical_bits H hf.imm s j).1,
    (physical_bits H hf.imm s j).2,?_⟩⟩
  cases j
  · exact ha
  · exact hb

end SphereQ.Attachments.Pass
end
#print axioms SphereQ.Attachments.Pass.valid
#print axioms SphereQ.Attachments.Pass.sized
#print axioms SphereQ.Attachments.Pass.both_sides
