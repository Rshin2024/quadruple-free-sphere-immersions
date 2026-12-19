import FootPathLine

/-!
# Paths of two-dimensional derivatives

First shear the second vector to a signed quarter-turn of the first,
then move the first through nonzero vectors, then reverse the shear
for the second endpoint. The actual signed areas stay nonzero.
-/

noncomputable section
namespace SphereQ.Attachments.FeetPath
open Set Filter Function Topology
open Mount (e₁ e₂)
open WallSwitch (vec)
open scoped ContDiff

def columns (u v : P) : PlaneMap :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p : P => p 0 • u + p 1 • v
    map_add' := by intro p q; simp [add_smul]; abel
    map_smul' := by intro s p; simp [smul_add,smul_smul] }

theorem columns_apply (u v p : P) : columns u v p = p 0 • u + p 1 • v := rfl

theorem columns_of (A : PlaneMap) : columns (A e₁) (A e₂) = A := by
  apply ContinuousLinearMap.ext
  intro p
  rw [columns_apply,← map_smul A,← map_smul A,← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [e₁,e₂]

theorem columns_rank {u v : P} (h : area u v ≠ 0) : Injective (columns u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [columns_apply] at hp
  have h₀ := congrArg (fun z => area z v) hp
  have h₁ := congrArg (area u) hp
  simp only [area_add_left,area_left_smul,area_same,mul_zero,add_zero,area_zero_left] at h₀
  simp only [area_add_right,area_right_smul,area_same,mul_zero,zero_add,area_zero_right] at h₁
  have hp0 := (mul_eq_zero.mp h₀).resolve_right h
  have hp1 := (mul_eq_zero.mp h₁).resolve_right h
  ext i
  fin_cases i <;> simp [hp0,hp1]

def turn : PlaneMap :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p : P => vec (-p 1,p 0)
    map_add' := by intro p q; ext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intro a p; ext i; fin_cases i <;> simp }

theorem turn_area (p : P) : area p (turn p) = ‖p‖^2 := by
  rw [MarkedDisks.plane_norm]
  change p 0 * p 0 - p 1 * -p 1 = _
  ring

def depart (t : ℝ) := Real.smoothTransition (4*t)
def arrive (t : ℝ) := Real.smoothTransition (4*t-3)
def clock (t : ℝ) := 2*t-1/2

def second (s : ℝ) (d : ℝ → P) (u v : P) (t : ℝ) :=
  (1-depart t) • u + (depart t-arrive t) • (s • turn (d (clock t))) + arrive t • v

theorem depart_smooth : ContDiff ℝ ∞ depart :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
theorem arrive_smooth : ContDiff ℝ ∞ arrive :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem clock_smooth : ContDiff ℝ ∞ clock :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

variable {d : ℝ → P} {s : ℝ} {u v : P}

theorem second_smooth (s : ℝ) (hd : ContDiff ℝ ∞ d) (u v : P) :
    ContDiff ℝ ∞ (second s d u v) := by
  have ha := depart_smooth
  have hb := arrive_smooth
  have hc := turn.contDiff.comp (hd.comp clock_smooth)
  unfold second
  fun_prop

theorem second_start (s : ℝ) (d : ℝ → P) (u v : P) {t : ℝ} (ht : t ≤ 0) :
    second s d u v t = u := by
  have h₁ : depart t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₂ : arrive t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [second,h₁,h₂]

theorem second_end (s : ℝ) (d : ℝ → P) (u v : P) {t : ℝ} (ht : 1 ≤ t) :
    second s d u v t = v := by
  have h₁ : depart t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h₂ : arrive t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [second,h₁,h₂]

theorem second_area (hs : s ≠ 0) (hd : ∀ t, d t ≠ 0)
    (h₀ : ∀ t ≤ 0, 0 < s * area (d t) u) (h₁ : ∀ t ≥ 1, 0 < s * area (d t) v)
    (t : ℝ) : 0 < s * area (d (clock t)) (second s d u v t) := by
  have hm : 0 < s * area (d (clock t)) (s • turn (d (clock t))) := by
    rw [area_right_smul,turn_area,← mul_assoc,← pow_two]
    exact mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos (norm_pos_iff.mpr (hd _)))
  rcases le_or_gt t (1/4) with ht|ht
  · have hz : arrive t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have ha := h₀ (clock t) (by unfold clock; linarith)
    have hv := MarkedProfile.mix_pos
      (show depart t ∈ Icc (0:ℝ) 1 from
        ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) ha hm
    rw [second,hz,zero_smul,add_zero,sub_zero,area_add_right,
      area_right_smul,area_right_smul (depart t)]
    unfold MarkedProfile.mix at hv
    linarith only [hv]
  have hp : depart t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [second,hp,sub_self,zero_smul,zero_add]
  rcases le_or_gt t (3/4) with hu|hu
  · have hz : arrive t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz,sub_zero,one_smul,zero_smul,add_zero]
    exact hm
  have hb := h₁ (clock t) (by unfold clock; linarith)
  have hv := MarkedProfile.mix_pos
    (show arrive t ∈ Icc (0:ℝ) 1 from
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) hm hb
  rw [area_add_right,area_right_smul,area_right_smul (arrive t)]
  unfold MarkedProfile.mix at hv
  linarith only [hv]

theorem matrix_path {A B : PlaneMap} (h : 0 < jac A * jac B) :
    ∃ M : ℝ → PlaneMap, ContDiff ℝ ∞ (fun z : ℝ × P => M z.1 z.2) ∧
      (∀ t, Injective (M t)) ∧ (∀ t ≤ 0, M t = A) ∧ (∀ t ≥ 1, M t = B) := by
  have he (C : PlaneMap) : jac C = area (C e₁) (C e₂) := by unfold jac area; ring
  have hA : jac A ≠ 0 := (mul_ne_zero_iff.mp h.ne').1
  have hB : jac B ≠ 0 := (mul_ne_zero_iff.mp h.ne').2
  have hx : A e₁ ≠ 0 := by intro hz; rw [he,hz,area_zero_left] at hA; contradiction
  have hy : B e₁ ≠ 0 := by intro hz; rw [he,hz,area_zero_left] at hB; contradiction
  obtain ⟨d,hd,hn,h₀,h₁⟩ := vector_path hx hy
  let w := second (jac A) d (A e₂) (B e₂)
  refine ⟨fun t => columns (d (clock t)) (w t),?_,?_,?_,?_⟩
  · have hu : ContDiff ℝ ∞ (fun z : ℝ × P => d (clock z.1)) :=
      hd.comp (clock_smooth.comp contDiff_fst)
    have hv : ContDiff ℝ ∞ (fun z : ℝ × P => w z.1) :=
      (second_smooth _ hd _ _).comp contDiff_fst
    have hp (i : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ × P => z.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    exact ((hp 0).smul hu).add ((hp 1).smul hv)
  · intro t
    have ha (s) (ht : s ≤ 0) : 0 < jac A * area (d s) (A e₂) := by
      rw [h₀ s ht,← he,← pow_two]; exact sq_pos_of_ne_zero hA
    have hb (s) (ht : 1 ≤ s) : 0 < jac A * area (d s) (B e₂) := by
      rw [h₁ s ht,← he]; exact h
    exact columns_rank (mul_ne_zero_iff.mp (second_area hA hn ha hb t).ne').2
  · intro t ht
    dsimp only [w]
    rw [h₀ (clock t) (by unfold clock; linarith),second_start _ _ _ _ ht,columns_of]
  · intro t ht
    dsimp only [w]
    rw [h₁ (clock t) (by unfold clock; linarith),second_end _ _ _ _ ht,columns_of]

end SphereQ.Attachments.FeetPath
