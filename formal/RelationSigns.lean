import RelationData
import Mathlib.Tactic.IntervalCases

/-!
# Counting the actual signs of the selected sheets
-/

noncomputable section
namespace SphereQ.Insertion
open Mount
open TestSpheres (eligible firstFour)

variable {a : Y} {D : Operations a} {m : ℕ}

/-- At 4 the only available sign is inward. At the other counts choose
the outward representative of the operation. -/
def op (D : Operations a) (m : ℕ) := D m (decide (m = 4))

def pattern (m : ℕ) : Signs :=
  ![decide (0 < m),decide (1 < m),decide (3 < m),decide (2 < m),false]

theorem pattern_count (hm : m ≤ 4) : count (pattern m ∘ firstFour) = m := by
  interval_cases m <;> decide

theorem pattern_left (hm : m ≤ 4) : pattern m (firstFour 2) = decide (m = 4) := by
  interval_cases m <;> decide

theorem pattern_other (hm : m ≤ 4) (β : Bool) (hβ : Available m β) :
    β = pattern m (firstFour 0) ∨ β = pattern m (firstFour 2) := by
  cases β <;> interval_cases m <;> first | decide | simp [Available] at hβ

theorem pattern_five (hm : m ≤ 4) : count (pattern m) = m := by
  interval_cases m <;> decide

theorem op_available (hm : m ≤ 4) : Available m (decide (m = 4)) := by
  unfold Available
  split <;> simp_all
  omega

theorem bit_bound (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide

theorem available (c : FourBits) (k : Fin 4) : Available (count c) (c k) := by
  have h0 := bit_bound (c 0)
  have h1 := bit_bound (c 1)
  have h2 := bit_bound (c 2)
  have h3 := bit_bound (c 3)
  unfold count
  rw [Fin.sum_univ_four]
  fin_cases k <;> simp only [Available] <;> split <;> rename_i h <;>
    simp at h <;> rw [h] <;> simp <;> omega

theorem count_remove (b : Signs) (i : Fin 5) :
    count b = (b i).toNat + count (b ∘ i.succAbove) := by
  exact Fin.sum_univ_succAbove (fun j => (b j).toNat) i

theorem count_flip (c : FourBits) (j : Fin 4) :
    count (flip c j) + (c j).toNat = count c + (!c j).toNat := by
  have hf (k : Fin 3) : flip c j (j.succAbove k) = c (j.succAbove k) := by
    rw [flip,Function.update_of_ne (Fin.succAbove_ne _ _)]
  unfold count
  rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove (fun i => (c i).toNat) j]
  simp_rw [hf]
  rw [flip,Function.update_self]
  omega

theorem ordinary_choice (b : Signs) (hm : 1 ≤ count b) (hu : count b ≤ 4)
    (s : Bool) (i : Fin 5) :
    ∃ k j : Fin 4, eligible s k ∧ j ≠ k ∧ b (i.succAbove j) ≠ b i := by
  have h : ∃ j, b (i.succAbove j) ≠ b i := by
    by_contra! hn
    have he : b = fun _ => b i := by
      funext l
      by_cases hl : l = i
      · rw [hl]
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hl
      exact hn k
    cases hi : b i
    · rw [he,hi] at hm
      exact (by decide : ¬1 ≤ count (fun _ : Fin 5 => false)) hm
    · rw [he,hi] at hu
      exact (by decide : ¬count (fun _ : Fin 5 => true) ≤ 4) hu
  obtain ⟨j,hj⟩ := h
  have hp : ∃ k, eligible s k ∧ j ≠ k := by cases s <;> fin_cases j <;> decide
  obtain ⟨k,hk,he⟩ := hp
  exact ⟨k,j,hk,he,hj⟩

theorem sign_pair (b : Signs) (i : Fin 5) (j : Fin 4) (he : b (i.succAbove j) ≠ b i) :
    count (b ∘ i.succAbove) = (if b i then count b - 1 else count b) ∧
    count (flip (b ∘ i.succAbove) j) = (if b i then count b else count b - 1) := by
  have hr := count_remove b i
  have hf := count_flip (b ∘ i.succAbove) j
  simp only [Function.comp_apply] at hf
  cases h : b i <;> cases hj : b (i.succAbove j) <;>
    simp [h,hj] at he hr hf ⊢ <;> omega

end SphereQ.Insertion
