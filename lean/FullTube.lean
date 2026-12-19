import Bend
/-!
# Checking the ends as well as the thin part of the cylinder

The local bend theorems in Bend.lean are proved on the nonnegative ray.
The actual small spherical cap can extend to a *negative* parameter, and
the large foot disk is much wider than the stem. We check a variable-width
region containing both. The label parameter q is distance along the
straight ray, extended to a signed coordinate behind the origin.
-/

noncomputable section
open MarkedBend Set Filter
open scoped Topology RealInnerProductSpace
namespace EntireStem
abbrev E := MarkedBend.Step.Space

variable {a : Fin 3 → ℝ} {L r q t : ℝ} {n m : E}

structure Allowed (a : Fin 3 → ℝ) (L r q : ℝ) (n : E) : Prop where
  back : - (L / 10000) ≤ q
  radius : ‖n‖ ≤ L
  thin : q ≤ 10 * L → ‖n‖ ≤ L/10000
  perpendicular : ⟪n,deriv (improved a L r) q⟫ = 0

theorem raynorm (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    ‖improved a L r q‖ = |q| := by
  obtain ⟨_, _, h⟩ := Cutoff.admissible.direction_bounds ha
  rw [improved, Step.center, norm_smul, h.unit, mul_one, Real.norm_eq_abs]

lemma along_ray {γ : ℝ → E} (d : E)
    (h : γ =ᶠ[𝓝 q] fun x => x • d) :
    γ q = q • d ∧ deriv γ q = d ∧ deriv (deriv γ) q = 0 := by
  have hd : deriv γ =ᶠ[𝓝 q] fun _ => d := by
    filter_upwards [eventually_eventually_nhds.mpr h] with x hx
    change γ =ᶠ[𝓝 x] (fun z => z • d) at hx
    rw [hx.deriv_eq]
    simpa using ((hasDerivAt_id' x).smul_const d).deriv
  exact ⟨h.self_of_nhds, hd.self_of_nhds, hd.deriv_eq.trans (deriv_const _ _)⟩

def dir (a : Fin 3 → ℝ) (r : ℝ) : E := Step.direction Cutoff.S a r

lemma unit_dir (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) :
    ‖dir a r‖ = 1 := by
  obtain ⟨_, _, h⟩ := Cutoff.admissible.direction_bounds ha
  exact h.unit r

theorem left (hL : 0 < L) (hq : q < 4 * L) (a : Fin 3 → ℝ) (r : ℝ) :
    improved a L r =ᶠ[𝓝 q] fun x => x • dir a r := by
  filter_upwards [gt_mem_nhds hq] with x hx
  exact Cutoff.admissible.inner a hL (le_of_lt hx) r

theorem right (hL : 0 < L) (hq : 6 * L < q) (a : Fin 3 → ℝ) (r : ℝ) :
    improved a L r =ᶠ[𝓝 q] fun x => x • dir a 0 := by
  filter_upwards [lt_mem_nhds hq] with x hx
  have h : (6 * L - x) / (2 * L) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hx)) (by positivity)
  rw [improved, Step.center, (Cutoff.admissible.low _ h).1, mul_zero]
  rfl

theorem equal_on_line {d : E} (hd : ‖d‖ = 1)
    (h : improved a L r =ᶠ[𝓝 q] fun x => x • d)
    (k : improved a L r =ᶠ[𝓝 t] fun x => x • d)
    (hq : Allowed a L r q n) (ht : Allowed a L r t m)
    (he : improved a L r q + n = improved a L r t + m) : q=t := by
  have hn := hq.perpendicular
  have hm := ht.perpendicular
  rw [(along_ray d h).2.1] at hn
  rw [(along_ray d k).2.1] at hm
  have eq := congrArg (fun z => ⟪z,d⟫) he
  simpa only [h.self_of_nhds, k.self_of_nhds, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hd, hn, hm, one_pow, add_zero, mul_one] using eq

lemma equal_abs_bound (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hq : Allowed a L r q n) (ht : Allowed a L r t m)
    (he : improved a L r q + n = improved a L r t + m) :
    |q| ≤ |t| + 2*L := by
  have h : improved a L r q = improved a L r t + (m-n) := by
    rw [← add_sub_assoc, ← he, add_sub_cancel_right]
  calc
    _ = ‖improved a L r q‖ := (raynorm ha _ _ _).symm
    _ ≤ ‖improved a L r t‖ + ‖m-n‖ := by rw [h]; exact norm_add_le _ _
    _ ≤ _ := by rw [raynorm ha]; linarith [norm_sub_le m n,hq.radius,ht.radius]

theorem equal_if_negative (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (h : q < 0)
    (hq : Allowed a L r q n) (ht : Allowed a L r t m)
    (he : improved a L r q + n = improved a L r t + m) : q=t := by
  have hh := equal_abs_bound ha ht hq he.symm
  rw [abs_of_neg h] at hh
  have hi : t < 4 * L := by linarith [le_abs_self t,hq.back]
  exact equal_on_line (unit_dir ha r) (left hL (by linarith) a r)
    (left hL hi a r) hq ht he

theorem equal_if_large (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (h : 10 * L < q) (k : 0 ≤ t)
    (hq : Allowed a L r q n) (ht : Allowed a L r t m)
    (he : improved a L r q + n = improved a L r t + m) : q=t := by
  have hh := equal_abs_bound ha hq ht he
  rw [abs_of_nonneg k] at hh
  have hi : 6 * L < t := by linarith [le_abs_self q]
  exact equal_on_line (unit_dir ha 0) (right hL (by linarith) a r)
    (right hL hi a r) hq ht he

/-- Covers the entire varying-thickness disk bundle, even on the front of
the bubble and the much wider back plane. -/
theorem inj (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) (hr : r ∈ Icc (0:ℝ) 1)
    (hq : Allowed a L r q n) (ht : Allowed a L r t m)
    (he : improved a L r q + n = improved a L r t + m) : q=t ∧ n=m := by
  have hqt : q=t := by
    rcases lt_or_ge q 0 with h|h
    · exact equal_if_negative ha hL h hq ht he
    rcases lt_or_ge t 0 with k|k
    · exact (equal_if_negative ha hL k ht hq he.symm).symm
    rcases le_or_gt q (10*L) with u|u
    · rcases le_or_gt t (10*L) with v|v
      · have small : 3000/L*(L/10000) < 1 := by field_simp; norm_num
        exact ((improved_bend ha hL hr).normal_disks_injective h k hq.perpendicular
          (hq.thin u) ht.perpendicular (ht.thin v) small he).1
      · exact (equal_if_large ha hL v h ht hq he.symm).symm
    · exact equal_if_large ha hL u k hq ht he
  subst t
  exact ⟨rfl,add_left_cancel he⟩

theorem misses_zero (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (hr : r ∈ Icc (0:ℝ) 1) (hq : Allowed a L r q n)
    (avoid : q = 0 → n ≠ 0) : improved a L r q + n ≠ 0 := by
  have hz : Allowed a L r 0 0 := by
    refine ⟨by linarith,by simpa using hL.le, ?_, by simp⟩
    intro; rw [norm_zero]; positivity
  intro he
  have h' : improved a L r q + n = improved a L r 0 + 0 := by
    rw [he, improved, Step.center,zero_smul,add_zero]
  obtain ⟨h,k⟩ := inj ha hL hr hq hz h'
  exact avoid h k

lemma regular_straight {d : E} (hd : ‖d‖ = 1)
    (h : improved a L r =ᶠ[𝓝 q] fun x => x • d)
    {u : ℝ} {w : E}
    (htan : ⟪w, deriv (improved a L r) q⟫ + u * ⟪n, deriv (deriv (improved a L r)) q⟫ = 0)
    (hker : u • deriv (improved a L r) q + w = 0) : u = 0 ∧ w = 0 := by
  obtain ⟨_,hv,ha⟩ := along_ray d h
  rw [hv,ha,inner_zero_right,mul_zero,add_zero] at htan
  rw [hv] at hker
  have hh := congrArg (fun z => ⟪z,d⟫) hker
  simp only [inner_add_left,real_inner_smul_left,htan,real_inner_self_eq_norm_sq,
    hd,one_pow,mul_one,add_zero,inner_zero_left] at hh
  subst u
  exact ⟨rfl,by simpa using hker⟩

theorem regular (ha : ∀ i, a i = -1 ∨ a i = 1)
    (hL : 0 < L) (hr : r ∈ Icc (0:ℝ) 1) (hq : Allowed a L r q n)
    {u : ℝ} {w : E}
    (htan : ⟪w, deriv (improved a L r) q⟫ + u * ⟪n, deriv (deriv (improved a L r)) q⟫ = 0)
    (hker : u • deriv (improved a L r) q + w = 0) : u = 0 ∧ w = 0 := by
  rcases le_or_gt 0 q with h|h
  · rcases le_or_gt q (10*L) with k|k
    · have hs : q ∈ Ici (0:ℝ) := h
      exact (improved_bend ha hL hr).differential_injective hs (uniqueDiffOn_Ici 0 q hs)
        (hq.thin k) (by field_simp; norm_num) htan hker
    · exact regular_straight (unit_dir ha 0) (right hL (by linarith) a r) htan hker
  exact regular_straight (unit_dir ha r) (left hL (by linarith) a r) htan hker

end EntireStem
end

#print axioms EntireStem.inj
#print axioms EntireStem.regular
#print axioms EntireStem.misses_zero
