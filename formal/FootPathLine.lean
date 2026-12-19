import OrientationLaw

/-!
# Collision-free motion of finitely many points in a plane

Move through one intermediate configuration on a line. The slope of
the line is chosen outside the finite set of slopes of differences at
both endpoints. Then no pair collides during either straight leg. Both
legs are smoothly timed and have stationary tails.
-/

noncomputable section
namespace SphereQ.Attachments.FeetPath
open Set Function
open WallSwitch (vec)
open scoped ContDiff

def area (u v : P) := u 0 * v 1 - u 1 * v 0

theorem area_left_smul (s : ℝ) (u v : P) : area (s • u) v = s * area u v := by
  simp [area]; ring

theorem area_right_smul (s : ℝ) (u v : P) : area u (s • v) = s * area u v := by
  simp [area]; ring

theorem area_add_left (u v w : P) : area (u+v) w = area u w + area v w := by
  simp [area]; ring

theorem area_add_right (u v w : P) : area u (v+w) = area u v + area u w := by
  simp [area]; ring

@[simp] theorem area_same (u : P) : area u u = 0 := by simp [area,mul_comm]
@[simp] theorem area_zero_left (u : P) : area 0 u = 0 := by simp [area]
@[simp] theorem area_zero_right (u : P) : area u 0 = 0 := by simp [area]

theorem slope_avoiding {ι : Type} [Finite ι] (v : ι → P) :
    ∃ d : P, ∀ i, v i ≠ 0 → area (v i) d ≠ 0 := by
  obtain ⟨r,hr⟩ := (finite_range (fun i => v i 1 / v i 0)).exists_notMem
  refine ⟨vec (1,r),fun i hi he => ?_⟩
  change v i 0 * r - v i 1 * 1 = 0 at he
  by_cases h : v i 0 = 0
  · have h' : v i 1 = 0 := by rw [h] at he; linarith
    apply hi
    exact PiLp.ext fun j => by fin_cases j <;> simp [h,h']
  apply hr
  exact ⟨i,(div_eq_iff h).mpr (by linarith)⟩

def first (t : ℝ) := Real.smoothTransition (3*t)
def last (t : ℝ) := Real.smoothTransition (3*t-2)

def bend (u v d : P) (t : ℝ) :=
  (1-first t) • u + (first t - last t) • d + last t • v

theorem first_smooth : ContDiff ℝ ∞ first :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
theorem last_smooth : ContDiff ℝ ∞ last :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem bend_smooth (u v d : P) : ContDiff ℝ ∞ (bend u v d) :=
  (((contDiff_const.sub first_smooth).smul contDiff_const).add
    ((first_smooth.sub last_smooth).smul contDiff_const)).add (last_smooth.smul contDiff_const)

theorem bend_start (u v d : P) {t : ℝ} (ht : t ≤ 0) : bend u v d t = u := by
  have h₁ : first t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₂ : last t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [bend,h₁,h₂]

theorem bend_end (u v d : P) {t : ℝ} (ht : 1 ≤ t) : bend u v d t = v := by
  have h₁ : first t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h₂ : last t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [bend,h₁,h₂]

theorem bend_sub (u v d u' v' d' : P) (t : ℝ) :
    bend u v d t - bend u' v' d' t = bend (u-u') (v-v') (d-d') t := by
  simp only [bend,smul_sub]
  abel

private theorem segment_ne {u d : P} (h : area u d ≠ 0) (s : ℝ) :
    (1-s) • u + s • d ≠ 0 := by
  intro he
  have h₁ := congrArg (fun v => area v d) he
  have h₂ := congrArg (area u) he
  simp only [area_add_left,area_left_smul,area_same,mul_zero,add_zero,area_zero_left] at h₁
  simp only [area_add_right,area_right_smul,area_same,mul_zero,zero_add,area_zero_right] at h₂
  exact h (by linarith)

theorem bend_ne {u v d : P} (hu : area u d ≠ 0) (hv : area v d ≠ 0) (t : ℝ) :
    bend u v d t ≠ 0 := by
  rcases le_total t (1/2) with ht|ht
  · have h : last t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simpa [bend,h] using segment_ne hu (first t)
  have h : first t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [bend,h,sub_self,zero_smul,zero_add,add_comm]
  simpa only [sub_sub_cancel] using segment_ne hv (1-last t)

theorem vector_path {u v : P} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c : ℝ → P, ContDiff ℝ ∞ c ∧ (∀ t, c t ≠ 0) ∧
      (∀ t ≤ 0, c t = u) ∧ (∀ t ≥ 1, c t = v) := by
  obtain ⟨d,hd⟩ := slope_avoiding (fun b : Bool => if b then u else v)
  have h1 : area u d ≠ 0 := hd true hu
  have h2 : area v d ≠ 0 := hd false hv
  exact ⟨_,bend_smooth u v d,bend_ne h1 h2,fun _ => bend_start _ _ _,fun _ => bend_end _ _ _⟩

theorem centers {n : ℕ} {u v : Fin n → P} (hu : Injective u) (hv : Injective v) :
    ∃ c : Fin n → ℝ → P, (∀ i, ContDiff ℝ ∞ (c i)) ∧
      (∀ t, Injective (fun i => c i t)) ∧ (∀ i, c i 0 = u i) ∧ (∀ i, c i 1 = v i) := by
  let seq := fun p : Bool × Fin n × Fin n =>
    if p.1 then u p.2.1 - u p.2.2 else v p.2.1 - v p.2.2
  obtain ⟨d,hd⟩ := slope_avoiding seq
  let w := fun i : Fin n => (i.val : ℝ) • d
  refine ⟨fun i => bend (u i) (v i) (w i),fun _ => bend_smooth _ _ _,?_,
    fun _ => bend_start _ _ _ le_rfl,fun _ => bend_end _ _ _ le_rfl⟩
  intro t i j he
  by_contra hij
  have ht : (i.val : ℝ) - j.val ≠ 0 := sub_ne_zero.mpr
    (fun h => hij (Fin.ext (Nat.cast_injective h)))
  have h₁ : area (u i - u j) d ≠ 0 := hd (true,i,j) (sub_ne_zero.mpr (hu.ne hij))
  have h₂ : area (v i - v j) d ≠ 0 := hd (false,i,j) (sub_ne_zero.mpr (hv.ne hij))
  have hl : w i - w j = ((i.val : ℝ) - j.val) • d := (sub_smul _ _ _).symm
  have h₃ : area (u i-u j) (w i-w j) ≠ 0 := by rw [hl,area_right_smul]; exact mul_ne_zero ht h₁
  have h₄ : area (v i-v j) (w i-w j) ≠ 0 := by rw [hl,area_right_smul]; exact mul_ne_zero ht h₂
  exact bend_ne h₃ h₄ t ((bend_sub _ _ _ _ _ _ t).symm.trans (sub_eq_zero.mpr he))

end SphereQ.Attachments.FeetPath
