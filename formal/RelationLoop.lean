import RelationCount

/-!
# The loop relation and its reduction to one operation
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open TestSpheres (Scale eventTime)

variable {a : Y} {D : Operations a} {w : S → Bool} {m : ℕ}

theorem Evaluate.loop (hD : Evaluate D w) (b : Signs) (hm : 1 ≤ count b) (hu : count b ≤ 4)
    (hc : Function.Commute (op D (count b)) (op D (count b-1))) (c : Pointed a) :
    op D (count b) (op D (count b-1) c) = c := by
  obtain ⟨f,x,W,hf,_,ha⟩ := Mount.in_class a c
  obtain ⟨r,h⟩ := TestSpheres.scale_exists
  let B := assign w x b
  have h0 := hf.transport (W.five_start hf.good h B).symm
  have h1 : At ({a}ᶜ) (W.five r B (805*r)) c := by rw [W.five_closed h]; exact h0
  have hreg := W.five_regular hf.good.imm h B
  have htrans := W.five_transverse hf.good h B 0 (805*r)
  have hstep : ∀ z ∈ singular (W.five r B), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ y,
      At ({a}ᶜ) (W.five r B (z-window L)) y →
      (z ∈ {t | selected r b t} →
        At ({a}ᶜ) (W.five r B (z+window L)) (op D (count b) y)) ∧
      (z ∉ {t | selected r b t} →
        At ({a}ᶜ) (W.five r B (z+window L)) (op D (count b-1) y)) := by
    rw [W.loop_times hf.good.free h]
    rintro _ ⟨⟨s,i⟩,rfl⟩
    exact hD.five_step hf.good ha h b hm hu s i
  have he := counted hreg (W.five_inside hf.good h B) (by linarith [h.pos])
    htrans h0.good.free h1.good.free {t | selected r b t} hc hstep h0
  rw [selected_count hf.good.free h B b,unselected_count hf.good h B b,
    (hD.involutive hu).iterate_odd (show Odd 5 from ⟨2,rfl⟩),
    (hD.involutive (show count b - 1 ≤ 4 by omega)).iterate_odd (show Odd 5 from ⟨2,rfl⟩)] at he
  exact he.unique h1 (Joined.refl h1.good)

theorem Evaluate.adjacent (hD : Evaluate D w) (hm : 1 ≤ m) (hu : m ≤ 4)
    (hc : Function.Commute (op D m) (op D (m-1))) : op D m = op D (m-1) := by
  funext c
  have he := pattern_five hu
  have hc' : Function.Commute (op D (count (pattern m))) (op D (count (pattern m)-1)) := by
    rw [he]; exact hc
  have h := hD.loop (pattern m) (by omega) (by omega) hc' c
  rw [he] at h
  exact (congrArg (op D m) h.symm).trans (hD.involutive hu _)

theorem Evaluate.collapse_of_commute (hD : Evaluate D w)
    (hc : ∀ i j, i ≤ 4 → j ≤ 4 → Function.Commute (op D i) (op D j)) :
    Function.Involutive (D 0 false) ∧ ∀ m β, Available m β → D m β = D 0 false := by
  have he (m : ℕ) (hm : m ≤ 4) : op D m = op D 0 := by
    induction m with
    | zero => rfl
    | succ j ih =>
      exact (hD.adjacent (by omega) hm (hc _ _ hm (by omega))).trans (ih (by omega))
  exact ⟨hD.involutive (show 0 ≤ 4 by decide),
    fun _ _ h => (hD.same h).trans (he _ h.bound)⟩

end SphereQ.Insertion
