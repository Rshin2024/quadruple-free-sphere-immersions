import Mount

/-!
# The local insertion evaluations used by the relation proof

The operations act on the actual smooth pointed classes. True denotes
an inward orientation. Each evaluation compares a departure slice with
a specific disk insertion in the constructed chart. The operators are
never assumed to satisfy any composition, equality or loop relation.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open TestSpheres (Pt Scale eligible priorFive)
open scoped ContDiff

abbrev Pointed (a : Y) := Classes ({a}ᶜ)
abbrev Operations (a : Y) := ℕ → Bool → Pointed a → Pointed a
abbrev FourBits := Fin 4 → Bool

def Available (m : ℕ) (β : Bool) : Prop :=
  if β then 1 ≤ m ∧ m ≤ 4 else m ≤ 3

def count {n : ℕ} (b : Fin n → Bool) := ∑ j, (b j).toNat

def flip (c : FourBits) (j : Fin 4) := Function.update c j (!(c j))

def Evaluated {a : Y} (D : Operations a) (c : FourBits) (k : Fin 4) (F G : Map) : Prop :=
  ∀ x, At ({a}ᶜ) F x → At ({a}ᶜ) G (D (count c) (c k) x)

def fourIn {a : Y} {f : Map} {x : S} (W : Window f x ({a}ᶜ)) (r : ℝ) (s : Bool)
    (b : Signs) (L : ℝ) := W.run 0 4 (TestSpheres.priorFour r s) b (window L)
def fiveIn {a : Y} {f : Map} {x : S} (W : Window f x ({a}ᶜ)) (r : ℝ) (s : Bool)
    (i : Fin 5) (b : Signs) (L : ℝ) := W.run 0 5 (priorFive r s i) b (window L)

/-- The local source chart may have either orientation relative to the
chosen orientation of S. All five signs are then changed together. -/
def assign (w : S → Bool) (x : S) (b : Signs) : Signs := polarities (w x) b

@[simp] theorem assign_twice (w : S → Bool) (x : S) (b : Signs) :
    assign w x (assign w x b) = b := by
  funext i
  simp [assign,polarities]

theorem assign_ne (w : S → Bool) (x : S) {b : Signs} {i j : Fin 5} (h : b i ≠ b j) :
    assign w x b i ≠ assign w x b j := by
  intro he
  have he' : assign w x (assign w x b) i = assign w x (assign w x b) j :=
    congrArg (fun v => xor (w x) v) he
  simp [h] at he'

structure Evaluate {a : Y} (D : Operations a) (w : S → Bool) : Prop where
  four : ∀ {f : Map} {x : S} (W : Window f x ({a}ᶜ)), Good ({a}ᶜ) f → W.Entry a →
    ∀ {r}, Scale r → ∀ s (b : Signs) k, eligible s k → ∀ M : Window.FourChart r s b k,
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L →
      JoinedIn (range (fourIn W r s b L))ᶜ a (W.world (atCenter M L)) →
      ∃ η, ChartMovie.widthOK L η ∧
        Evaluated D (assign w x b ∘ TestSpheres.firstFour) k (fourIn W r s b L) (W.insertion (b := b) M L η)
  exterior : ∀ {f : Map} {x : S} (W : Window f x ({a}ᶜ)), Good ({a}ᶜ) f → W.Entry a →
    ∀ {r}, Scale r → ∀ s i (b : Signs) k, eligible s k → ∀ M : Window.FiveChart r s i b k,
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L →
      JoinedIn (range (fiveIn W r s i b L))ᶜ a (W.world (atCenter M L)) →
      ∃ η, ChartMovie.widthOK L η ∧
        Evaluated D (assign w x b ∘ i.succAbove) k (fiveIn W r s i b L) (W.insertion (b := b) M L η)
  passage : ∀ {f : Map} {x : S} (W : Window f x ({a}ᶜ)), Good ({a}ᶜ) f → W.Entry a →
    ∀ {r}, Scale r → ∀ s i (b : Signs) k, eligible s k → ∀ j : Fin 4, j ≠ k →
    b (i.succAbove j) ≠ b i → ∀ M : Window.FiveChart r s i b k,
    ∀ᶠ L in 𝓝[>] (0:ℝ), W.Replaced (b := b) M L →
      (∃ t, W.WallExit a (priorFive r s i (window L)) b i (atCenter M L) t) →
      ∃ η, ChartMovie.widthOK L η ∧
        Evaluated D (flip (assign w x b ∘ i.succAbove) j) k (fiveIn W r s i b L) (W.insertion (b := b) M L η)

end SphereQ.Insertion
