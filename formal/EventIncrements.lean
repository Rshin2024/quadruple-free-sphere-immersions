import EventInverse

/-!
# Splitting physical time into four adapted coordinates

Take successive differences of time with one more level turned on at each
step. They telescope, so there is no remainder. Strict differentiability
controls these differences even arbitrarily close to a coordinate plane.
This gives a smooth variant of the integral construction in Section 5.1.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace ChartMovie.Crossing

def IsSign (s : ℝ) := s = -1 ∨ s = 1

theorem IsSign.ne {s : ℝ} (h : IsSign s) : s ≠ 0 := by
  rcases h with rfl|rfl <;> norm_num

theorem IsSign.sq {s : ℝ} (h : IsSign s) : s * s = 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem IsSign.mul {s t : ℝ} (h : IsSign s) (k : IsSign t) : IsSign (s * t) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num [IsSign]

def polarity (c : ℝ) : ℝ := if c < 0 then -1 else 1

theorem polarity_sign (c : ℝ) : IsSign (polarity c) := by
  unfold polarity IsSign
  split <;> simp

theorem polarity_pos {c : ℝ} (hc : c ≠ 0) : 0 < polarity c * c := by
  unfold polarity
  split <;> simp <;> grind

/-- A positive multiplier records both the zero set and its coorientation. -/
def SameSide (u v : ℝ) := ∃ r : ℝ, 0 < r ∧ u = r * v

theorem SameSide.eq_zero {u v : ℝ} (h : SameSide u v) : u = 0 ↔ v = 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  simp [hr.ne']

theorem SameSide.pos {u v : ℝ} (h : SameSide u v) : 0 < u ↔ 0 < v := by
  obtain ⟨r,hr,rfl⟩ := h
  exact mul_pos_iff_of_pos_left hr

theorem SameSide.scale {u v : ℝ} (h : SameSide u v) (s : ℝ) : SameSide (s*u) (s*v) := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r, hr, by ring⟩

theorem sameSide_of_error {x y c : ℝ} (hc : c ≠ 0)
    (he : |y - x*c| ≤ |c|/2 * |x|) :
    SameSide (polarity c * y) x := by
  by_cases hx : x = 0
  · simp only [hx,zero_mul,sub_zero,abs_zero,mul_zero,abs_nonpos_iff] at he
    exact ⟨1,one_pos,by simp [hx,he]⟩
  have hd : |y / x - c| ≤ |c|/2 := by
    rw [div_sub' hx, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hx)).mpr
    simpa only [mul_comm c x] using he
  refine ⟨polarity c * (y / x), ?_, by rw [mul_assoc, div_mul_cancel₀ _ hx]⟩
  rw [abs_le] at hd
  unfold polarity
  split
  · rename_i h
    rw [abs_of_neg h] at hd
    linarith
  · rename_i h
    have hp : 0 < c := lt_of_le_of_ne (le_of_not_gt h) hc.symm
    rw [abs_of_pos hp] at hd
    linarith

/-- Keep the first n levels and turn off the remaining levels. -/
def initial (n : ℕ) : Levels →L[ℝ] Levels :=
  ContinuousLinearMap.pi fun i : Fin 4 =>
    if i.val < n then ContinuousLinearMap.proj i else 0

theorem initial_apply (n : ℕ) (x : Levels) (i : Fin 4) :
    initial n x i = if i.val < n then x i else 0 := by
  simp [initial, apply_ite (fun f : Levels →L[ℝ] ℝ => f x)]

theorem initial_zero (x : Levels) : initial 0 x = 0 := by
  ext i
  simp [initial_apply]

theorem initial_four (x : Levels) : initial 4 x = x := by
  ext i
  simp [initial_apply, i.isLt]

theorem initial_difference (i : Fin 4) (x : Levels) :
    initial (i.val + 1) x - initial i.val x = x i • (Pi.single i 1 : Levels) := by
  ext j
  simp only [Pi.sub_apply,initial_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> first | omega | simp_all

/-- The time component of the inverse differential along the i-th axis. -/
def coefficient (T : Levels → ℝ) (i : Fin 4) : ℝ :=
  fderiv ℝ T 0 (Pi.single i 1)

def increments (T : Levels → ℝ) (x : Levels) : Levels := fun i =>
  T (initial (i.val + 1) x) - T (initial i.val x)

theorem increments_zero (T : Levels → ℝ) : increments T 0 = 0 := by
  ext i
  simp [increments]

theorem telescope (T : Levels → ℝ) (x : Levels) :
    increments T x 0 + increments T x 1 + increments T x 2 + increments T x 3 =
      T x - T 0 := by
  change T (initial 1 x) - T (initial 0 x) + (T (initial 2 x) - T (initial 1 x)) +
    (T (initial 3 x) - T (initial 2 x)) + (T (initial 4 x) - T (initial 3 x)) = _
  rw [initial_zero,initial_four]
  ring

variable {T : Levels → ℝ}

theorem increments_smooth (hs : Smooth0 T) : Smooth0 (increments T) := by
  have H (n : ℕ) : Smooth0 (T ∘ initial n) :=
    hs.comp (Eventually.of_forall fun _ => (initial n).contDiff.contDiffAt) (map_zero _)
  have hu : ∀ᶠ x in 𝓝 0, ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun z => increments T z i) x := by
    apply eventually_all.mpr
    intro i
    filter_upwards [H (i.val + 1), H i.val] with x h k
    exact h.sub k
  exact hu.mono fun _ hx => contDiffAt_pi.mpr hx

theorem increments_derivative (hs : Smooth0 T) (v : Levels) (i : Fin 4) :
    fderiv ℝ (increments T) 0 v i = v i * coefficient T i := by
  have ha (n : ℕ) : HasFDerivAt (T ∘ initial n)
      ((fderiv ℝ T 0).comp (initial n)) 0 := by
    have ht : HasFDerivAt T (fderiv ℝ T 0) (initial n 0) := by
      rw [map_zero]
      exact (hs.at_zero.differentiableAt (by simp)).hasFDerivAt
    exact ht.comp 0 (initial n).hasFDerivAt
  have hb := (ha (i.val+1)).sub (ha i.val)
  have hc := (hasFDerivAt_apply i (increments T 0)).comp 0
    ((increments_smooth hs).at_zero.differentiableAt (by simp)).hasFDerivAt
  have he := DFunLike.congr_fun (hc.unique hb) v
  change fderiv ℝ (increments T) 0 v i = fderiv ℝ T 0 (initial (i.val + 1) v) -
    fderiv ℝ T 0 (initial i.val v) at he
  rw [he, ← map_sub, initial_difference, map_smul, smul_eq_mul]
  rfl

theorem increments_rank (hs : Smooth0 T) (hn : ∀ i, coefficient T i ≠ 0) :
    Function.Injective (fderiv ℝ (increments T) 0) := by
  intro x y h
  ext i
  apply mul_right_cancel₀ (hn i)
  rw [← increments_derivative hs, ← increments_derivative hs, h]

theorem increments_signs (hs : Smooth0 T) (hn : ∀ i, coefficient T i ≠ 0) :
    ∀ᶠ x in 𝓝 0, ∀ i, SameSide (polarity (coefficient T i) * increments T x i) (x i) := by
  apply eventually_all.mpr
  intro i
  have ht : Tendsto (fun x => (initial (i.val + 1) x, initial i.val x)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [map_zero] using
      ((initial (i.val+1)).continuous.prodMk (initial i.val).continuous).tendsto 0
  have he := (hs.at_zero.hasStrictFDerivAt (by simp)).isLittleO.def
    (show 0 < |coefficient T i| / 2 by exact half_pos (abs_pos.mpr (hn i)))
  filter_upwards [ht.eventually he] with x hx
  change ‖increments T x i - fderiv ℝ T 0 (initial (i.val+1) x - initial i.val x)‖ ≤
    |coefficient T i| / 2 * ‖initial (i.val+1) x - initial i.val x‖ at hx
  rw [initial_difference, map_smul, smul_eq_mul, norm_smul, Pi.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  exact sameSide_of_error (hn i) hx

end ChartMovie.Crossing
end

#print axioms ChartMovie.Crossing.increments_rank
#print axioms ChartMovie.Crossing.increments_signs
