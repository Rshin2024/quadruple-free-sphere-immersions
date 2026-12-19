import FullTube
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# A global smooth normal frame for the specified bend

The direction can pass from a vector to its antipode. We use the last
coordinate vector as a common reference instead. At least one of the first
two coordinates of the raw path has absolute value one, so the direction
never hits the antipode of this reference. A second rotation aligns the
direction with the tangent, using their strictly positive inner product.

The constructions below are defined for every real time and station. The
isometries of the plane parametrize the whole normal space. We also retain
the ambient rotations, so the matching at the ends is an identity on the
parametrized circles and on the entire rigid end pieces.
-/

noncomputable section
open MarkedBend Submodule
open scoped RealInnerProductSpace ContDiff

namespace MarkedFrame

abbrev E := Step.Space
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Rotation

/-- Reflection across the plane with normal u. -/
def mirror (u : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection

/-- Two plane reflections carrying u to v when their lengths agree. -/
def rotate (u v : E) : E ≃ₗᵢ[ℝ] E := (mirror u).trans (mirror (u + v))

theorem rotate_axis {u v : E} (h : ‖u‖ = ‖v‖) : rotate u v u = v := by
  have he := reflection_sub (v := u) (w := -v) (by rw [norm_neg, h])
  rw [sub_neg_eq_add] at he
  rw [rotate, LinearIsometryEquiv.trans_apply, mirror, mirror,
    reflection_orthogonalComplement_singleton_eq_neg, map_neg, he, neg_neg]

theorem rotate_self (u : E) : rotate u u = LinearIsometryEquiv.refl ℝ E := by
  simp only [rotate, ← two_smul ℝ u, mirror,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)),
    reflection_trans_reflection]

/-- The determinant of the underlying endomorphism. -/
def det (A : E ≃ₗᵢ[ℝ] E) : ℝ := LinearMap.det A.toLinearEquiv.toLinearMap

theorem det_trans (A B : E ≃ₗᵢ[ℝ] E) : det (A.trans B) = det B * det A :=
  LinearMap.det_comp B.toLinearEquiv.toLinearMap A.toLinearEquiv.toLinearMap

theorem det_symm_one {A : E ≃ₗᵢ[ℝ] E} (h : det A = 1) : det A.symm = 1 := by
  have he := det_trans A.symm A
  rw [LinearIsometryEquiv.symm_trans_self, h, one_mul] at he
  rw [← he]
  exact LinearMap.det_id

theorem mirror_det {u : E} (h : u ≠ 0) : det (mirror u) = -1 := by
  rw [det, mirror, det_reflection, orthogonal_orthogonal, finrank_span_singleton h, pow_one]

theorem rotate_det {u v : E} (hu : u ≠ 0) (huv : u + v ≠ 0) :
    det (rotate u v) = 1 := by
  rw [rotate, det_trans, mirror_det hu, mirror_det huv, neg_one_mul, neg_neg]

section Smooth
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {u v x : D → E}

theorem mirror_smooth (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) (hn : ∀ z, u z ≠ 0) :
    ContDiff ℝ ∞ (fun z => mirror (u z) (x z)) := by
  have hd := (hu.inner ℝ hx).div ((hu.norm ℝ hn).pow 2)
    (fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn z)))
  have hf := hd.smul hu
  simp only [mirror, reflection_orthogonal_apply, reflection_singleton_apply, two_smul]
  exact ((hf.add hf).sub hx).neg

theorem rotate_smooth (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hx : ContDiff ℝ ∞ x) (hn : ∀ z, u z ≠ 0) (hne : ∀ z, u z + v z ≠ 0) :
    ContDiff ℝ ∞ (fun z => rotate (u z) (v z) (x z)) :=
  by
    simp only [rotate, LinearIsometryEquiv.trans_apply]
    exact mirror_smooth (u := fun z => u z + v z) (x := fun z => mirror (u z) (x z))
      (hu.add hv) (mirror_smooth hu hx hn) hne

end Smooth
end Rotation

def pole : E := EuclideanSpace.single 2 1

theorem pole_unit : ‖pole‖ = 1 := by simp [pole]

theorem pole_ne : pole ≠ 0 := norm_ne_zero_iff.mp (by rw [pole_unit]; exact one_ne_zero)

/-- The reference plane with its fixed ordered coordinates. -/
def inclusion : Plane →ₗᵢ[ℝ] E where
  toFun p := !₂[p 0, p 1, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

theorem inclusion_normal (p : Plane) : ⟪inclusion p, pole⟫ = 0 := by
  rw [pole, EuclideanSpace.inner_single_right]
  simp [inclusion]

variable {a : Fin 3 → ℝ} {L r q t : ℝ}

abbrev ν (a : Fin 3 → ℝ) := Step.direction Cutoff.S a

theorem unit (ha : ∀ i, a i = -1 ∨ a i = 1) (t : ℝ) : ‖ν a t‖ = 1 := by
  obtain ⟨_, _, h⟩ := Cutoff.admissible.direction_bounds ha
  exact h.unit t

theorem ν_ne (ha : ∀ i, a i = -1 ∨ a i = 1) (t : ℝ) : ν a t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit ha]; exact one_ne_zero)

theorem raw_ne (ha : ∀ i, a i = -1 ∨ a i = 1) (t : ℝ) : Step.raw Cutoff.S a t ≠ 0 := by
  have h := (Cutoff.admissible.raw_bounds ha t).1
  intro he
  rw [he, norm_zero] at h
  norm_num at h

theorem ν_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) : ContDiff ℝ ∞ (ν a) := by
  have hh : ContDiff ℝ ∞ (Step.raw Cutoff.S a) := by
    rw [contDiff_euclidean]
    intro i
    change ContDiff ℝ ∞ (fun t => a i + (1 - a i) * Cutoff.S (3 * t - i.val))
    have hs := Cutoff.smooth
    fun_prop
  exact ((hh.norm ℝ (raw_ne ha)).inv fun t =>
    norm_ne_zero_iff.mpr (raw_ne ha t)).smul hh

/-- One choice of reference suffices for all eight sign patterns. -/
theorem pole_add_ne (ha : ∀ i, a i = -1 ∨ a i = 1) (t : ℝ) : pole + ν a t ≠ 0 := by
  obtain ⟨j,hj⟩ := Cutoff.admissible.fixed_coords ha t
  obtain ⟨i,hi,hi'⟩ : ∃ i : Fin 3, i ≠ j ∧ i ≠ 2 := by
    by_cases h : j = 0
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨0, Ne.symm h, by decide⟩
  have hraw : Step.raw Cutoff.S a t i ≠ 0 := abs_pos.mp (by rw [(hj i hi).1]; norm_num)
  intro he
  have hc := congrArg (fun z : E => z i) he
  simp only [PiLp.add_apply, pole, EuclideanSpace.single, PiLp.single_apply, if_neg hi', zero_add,
    ν, Step.direction, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hc
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (raw_ne ha t))) hraw) hc

/-! ## The velocity on the full extension, including q = 0 -/

def time (L r q : ℝ) := r * Cutoff.S ((6 * L - q) / (2 * L))

def timeD (L r q : ℝ) := r * (Cutoff.S₁ ((6 * L - q) / (2 * L)) * (-1 / (2 * L)))

theorem time_smooth (L : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => time L z.1 z.2) := by
  have hs := Cutoff.smooth
  unfold time
  fun_prop

theorem time_deriv (L r q : ℝ) : HasDerivAt (time L r) (timeD L r q) q :=
  ((Cutoff.admissible.first _).comp q
    (((hasDerivAt_id' q).const_sub (6 * L)).div_const (2 * L))).const_mul r

theorem time_inner (hL : 0 < L) (hq : q ≤ 4 * L) (r : ℝ) :
    time L r q = r ∧ timeD L r q = 0 := by
  obtain ⟨hv,hd,_⟩ := Cutoff.admissible.high ((6 * L - q) / (2 * L))
    ((one_le_div (by positivity)).mpr (by linarith))
  simp [time, timeD, hv, hd]

theorem time_outer (hL : 0 < L) (hq : 6 * L ≤ q) (r : ℝ) :
    time L r q = 0 ∧ timeD L r q = 0 := by
  obtain ⟨hv,hd,_⟩ := Cutoff.admissible.low ((6 * L - q) / (2 * L))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (by positivity))
  simp [time, timeD, hv, hd]

theorem time_initial (L q : ℝ) : time L 0 q = 0 ∧ timeD L 0 q = 0 := by
  simp [time, timeD]

theorem velocity_eq (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    deriv (improved a L r) q =
      q • (timeD L r q • deriv (ν a) (time L r q)) + ν a (time L r q) := by
  have hν := ((contDiff_infty_iff_deriv.mp (ν_smooth ha)).1 (time L r q)).hasDerivAt
  have h := (hasDerivAt_id' q).fun_smul (hν.scomp q (time_deriv L r q))
  rw [one_smul] at h
  exact h.deriv

theorem velocity_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (improved a L z.1) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × ℝ => improved a L z.1)) :=
    (improved_smooth ha L).comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv_apply (n := ∞) (g := fun z => z.2) (k := fun _ => (1 : ℝ))
    contDiff_snd contDiff_const le_rfl

theorem ν_normal (ha : ∀ i, a i = -1 ∨ a i = 1) (t : ℝ) :
    ⟪ν a t, deriv (ν a) t⟫ = 0 := by
  have hd := ((contDiff_infty_iff_deriv.mp (ν_smooth ha)).1 t).hasDerivAt
  have hc := hd.inner ℝ hd
  have h1 : (fun u => ⟪ν a u, ν a u⟫) = (fun _ => (1 : ℝ)) := by
    funext u
    rw [real_inner_self_eq_norm_sq, unit ha, one_pow]
  rw [h1] at hc
  have he := hc.unique (hasDerivAt_const t (1 : ℝ))
  rw [real_inner_comm (ν a t)] at he
  linarith

/-- This pointwise identity does not require q > 0 or time in [0,1]. -/
theorem radial_velocity (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    ⟪ν a (time L r q), deriv (improved a L r) q⟫ = 1 := by
  rw [velocity_eq ha, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ν_normal ha, real_inner_self_eq_norm_sq, unit ha]
  ring

theorem velocity_ne (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    deriv (improved a L r) q ≠ 0 := by
  intro h
  have he := radial_velocity ha L r q
  rw [h, inner_zero_right] at he
  exact zero_ne_one he

def tangent (a : Fin 3 → ℝ) (L r q : ℝ) : E :=
  ‖deriv (improved a L r) q‖⁻¹ • deriv (improved a L r) q

theorem tangent_unit (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    ‖tangent a L r q‖ = 1 := by
  rw [tangent, norm_smul_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (velocity_ne ha L r q))]

theorem tangent_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => tangent a L z.1 z.2) := by
  have hv := velocity_smooth ha L
  exact ((hv.norm ℝ (fun z => velocity_ne ha L z.1 z.2)).inv
    (fun z => norm_ne_zero_iff.mpr (velocity_ne ha L z.1 z.2))).smul hv

theorem tangent_dot (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    0 < ⟪ν a (time L r q), tangent a L r q⟫ := by
  rw [tangent, real_inner_smul_right, radial_velocity ha, mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (velocity_ne ha L r q))

theorem tangent_add_ne (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    ν a (time L r q) + tangent a L r q ≠ 0 := by
  intro he
  have h := tangent_dot ha L r q
  rw [eq_neg_of_add_eq_zero_right he, inner_neg_right, real_inner_self_eq_norm_sq] at h
  exact (neg_nonpos.mpr (sq_nonneg _)).not_gt h

theorem tangent_flat (ha : ∀ i, a i = -1 ∨ a i = 1) (h : timeD L r q = 0) :
    tangent a L r q = ν a (time L r q) := by
  simp only [tangent, velocity_eq ha, h, zero_smul, smul_zero, zero_add, unit ha,
    inv_one, one_smul]

/-! ## Two proper rotations and the normal plane -/

/-- At each time and station, carry the reference axis first to the radial
direction and then to the tangent. -/
def steer (a : Fin 3 → ℝ) (L r q : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (rotate pole (ν a (time L r q))).trans
    (rotate (ν a (time L r q)) (tangent a L r q))

theorem steer_axis (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    steer a L r q pole = tangent a L r q := by
  rw [steer, LinearIsometryEquiv.trans_apply, rotate_axis (pole_unit.trans (unit ha _).symm),
    rotate_axis ((unit ha _).trans (tangent_unit ha L r q).symm)]

theorem steer_det (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    det (steer a L r q) = 1 := by
  rw [steer, det_trans, rotate_det pole_ne (pole_add_ne ha _),
    rotate_det (ν_ne ha _) (tangent_add_ne ha L r q), mul_one]

theorem steer_clm_apply (a : Fin 3 → ℝ) (L r q : ℝ) (x : E) :
    (steer a L r q).toLinearIsometry.toContinuousLinearMap x =
    rotate (ν a (time L r q)) (tangent a L r q) (rotate pole (ν a (time L r q)) x) := rfl

theorem steer_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (steer a L z.1 z.2).toLinearIsometry.toContinuousLinearMap) := by
  rw [contDiff_clm_apply_iff]
  intro x
  simp only [steer_clm_apply]
  have hν : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ν a (time L z.1 z.2)) :=
    (ν_smooth ha).comp (time_smooth L)
  have h₁ := rotate_smooth (u := fun _ => pole) (x := fun _ => x)
    contDiff_const hν contDiff_const (fun _ => pole_ne) (fun z => pole_add_ne ha (time L z.1 z.2))
  have h₂ := rotate_smooth hν (tangent_smooth ha L) h₁
    (fun z => ν_ne ha (time L z.1 z.2)) (fun z => tangent_add_ne ha L z.1 z.2)
  exact h₂

theorem steer_flat (ha : ∀ i, a i = -1 ∨ a i = 1) (h : timeD L r q = 0) :
    steer a L r q = rotate pole (ν a (time L r q)) := by
  rw [steer, tangent_flat ha h, rotate_self, LinearIsometryEquiv.trans_refl]

def straight (a : Fin 3 → ℝ) (r : ℝ) : Plane →ₗᵢ[ℝ] E :=
  (rotate pole (ν a r)).toLinearIsometry.comp inclusion

def frame (a : Fin 3 → ℝ) (L r q : ℝ) : Plane →ₗᵢ[ℝ] E :=
  (steer a L r q).toLinearIsometry.comp inclusion

theorem straight_apply (a : Fin 3 → ℝ) (r : ℝ) (x : Plane) :
    straight a r x = rotate pole (ν a r) (inclusion x) := rfl

theorem frame_apply (a : Fin 3 → ℝ) (L r q : ℝ) (x : Plane) :
    frame a L r q x = steer a L r q (inclusion x) := rfl

theorem straight_normal (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) (x : Plane) :
    ⟪straight a r x, Step.direction Cutoff.S a r⟫ = 0 := by
  have h := (rotate pole (ν a r)).inner_map_map (inclusion x) pole
  rw [rotate_axis (pole_unit.trans (unit ha _).symm), inclusion_normal] at h
  exact h

theorem frame_normal (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) (x : Plane) :
    ⟪frame a L r q x, deriv (improved a L r) q⟫ = 0 := by
  have h := (steer a L r q).inner_map_map (inclusion x) pole
  rw [steer_axis ha, inclusion_normal, tangent, real_inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (velocity_ne ha L r q)))

theorem straight_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => straight a z.1 z.2) := by
  simp only [straight_apply]
  have hν : ContDiff ℝ ∞ (fun z : ℝ × Plane => ν a z.1) := (ν_smooth ha).comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun z : ℝ × Plane => inclusion z.2) :=
    inclusion.contDiff.comp contDiff_snd
  exact rotate_smooth (u := fun _ => pole) contDiff_const hν hx
    (fun _ => pole_ne) (fun z => pole_add_ne ha z.1)

theorem frame_smooth_clm (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (frame a L z.1 z.2).toContinuousLinearMap) := by
  rw [contDiff_clm_apply_iff]
  intro x
  have h := (steer_smooth ha L).clm_apply (contDiff_const (c := inclusion x))
  exact h

theorem frame_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Plane => frame a L z.1.1 z.1.2 z.2) := by
  have hh : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Plane =>
      (frame a L z.1.1 z.1.2).toContinuousLinearMap) := (frame_smooth_clm ha L).comp contDiff_fst
  exact hh.clm_apply contDiff_snd

theorem frame_flat (ha : ∀ i, a i = -1 ∨ a i = 1) (h : timeD L r q = 0) :
    frame a L r q = straight a (time L r q) := by
  rw [frame, steer_flat ha h]
  rfl

theorem frame_inner (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) (hq : q ≤ 4 * L)
    (r : ℝ) : frame a L r q = straight a r := by
  obtain ⟨h,h'⟩ := time_inner hL hq r
  rw [frame_flat ha h', h]

theorem frame_outer (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) (hq : 6 * L ≤ q)
    (r : ℝ) : frame a L r q = straight a 0 := by
  obtain ⟨h,h'⟩ := time_outer hL hq r
  rw [frame_flat ha h', h]

theorem frame_initial (ha : ∀ i, a i = -1 ∨ a i = 1) (L q : ℝ) :
    frame a L 0 q = straight a 0 := by
  obtain ⟨h,h'⟩ := time_initial L q
  rw [frame_flat ha h', h]

/-- Normality plus dimension identifies the whole normal plane. -/
theorem normal_range {v : E} (hv : v ≠ 0) (F : Plane →ₗᵢ[ℝ] E)
    (h : ∀ x, ⟪F x, v⟫ = 0) : LinearMap.range F.toLinearMap = (ℝ ∙ v)ᗮ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h x)
  · have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    rw [LinearMap.finrank_range_of_inj (f := F.toLinearMap) F.injective,
      finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hv]
    exact finrank_euclideanSpace_fin

theorem frame_range (ha : ∀ i, a i = -1 ∨ a i = 1) (L r q : ℝ) :
    LinearMap.range (frame a L r q).toLinearMap =
      (ℝ ∙ deriv (improved a L r) q)ᗮ :=
  normal_range (velocity_ne ha L r q) _ (frame_normal ha L r q)

theorem straight_range (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) :
    LinearMap.range (straight a r).toLinearMap = (ℝ ∙ ν a r)ᗮ :=
  normal_range (ν_ne ha r) _ (straight_normal ha r)

/-! ## The relative rotation starts at the identity -/

/-- The lift in C3. Initial and final directions can be antipodal. -/
def lift (a : Fin 3 → ℝ) (r : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (rotate pole (ν a 0)).symm.trans (rotate pole (ν a r))

theorem lift_zero (a : Fin 3 → ℝ) : lift a 0 = LinearIsometryEquiv.refl ℝ E :=
  LinearIsometryEquiv.symm_trans_self _

theorem lift_det (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) : det (lift a r) = 1 := by
  rw [lift, det_trans, rotate_det pole_ne (pole_add_ne ha _),
    det_symm_one (rotate_det pole_ne (pole_add_ne ha _)), one_mul]

theorem lift_axis (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) : lift a r (ν a 0) = ν a r := by
  have h := rotate_axis (pole_unit.trans (unit ha 0).symm)
  have hk := (rotate pole (ν a 0)).symm_apply_apply pole
  rw [h] at hk
  rw [lift, LinearIsometryEquiv.trans_apply, hk, rotate_axis (pole_unit.trans (unit ha _).symm)]

theorem lift_frame (a : Fin 3 → ℝ) (r : ℝ) (x : Plane) :
    lift a r (straight a 0 x) = straight a r x := by
  rw [lift, LinearIsometryEquiv.trans_apply, straight_apply, straight_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem lift_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) :
    ContDiff ℝ ∞ (fun z : ℝ × E => lift a z.1 z.2) := by
  simp only [lift, LinearIsometryEquiv.trans_apply]
  exact rotate_smooth (u := fun _ => pole)
    contDiff_const ((ν_smooth ha).comp contDiff_fst)
    ((rotate pole (ν a 0)).symm.toLinearIsometry.contDiff.comp contDiff_snd)
    (fun _ => pole_ne) (fun _ => pole_add_ne ha _)

theorem inner_rigid (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hq : q ≤ 4 * L) (r : ℝ) (x : Plane) :
    improved a L r q + frame a L r q x =
      lift a r (q • ν a 0 + straight a 0 x) := by
  rw [map_add, map_smul, lift_axis ha, lift_frame, frame_inner ha hL hq r,
    improved, Cutoff.admissible.inner a hL hq r]

theorem outer_fixed (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hq : 6 * L ≤ q) (r : ℝ) (x : Plane) :
    improved a L r q + frame a L r q x = q • ν a 0 + straight a 0 x := by
  rw [frame_outer ha hL hq r]
  change q • ν a (time L r q) + _ = _
  rw [(time_outer hL hq r).1]

theorem initial_fixed (ha : ∀ i, a i = -1 ∨ a i = 1) (L q : ℝ) (x : Plane) :
    improved a L 0 q + frame a L 0 q x = q • ν a 0 + straight a 0 x := by
  rw [frame_initial ha L q]
  change q • ν a (time L 0 q) + _ = _
  rw [(time_initial L q).1]

/-! ## The actual framed map, with its full differential

The plane coordinate comes first, in the same order as the output of the
meridian map. We allow the large foot and the part behind the pole, with
the width bounds in FullTube. -/

def chart (a : Fin 3 → ℝ) (L r : ℝ) (z : Plane × ℝ) :=
  improved a L r z.2 + frame a L r z.2 z.1

private theorem smooth_sum (G : ℝ → ℝ → E) (F : ℝ → ℝ → Plane →ₗᵢ[ℝ] E)
    (hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => G z.1 z.2))
    (hf : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Plane => F z.1.1 z.1.2 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × (Plane × ℝ) => G z.1 z.2.2 + F z.1 z.2.2 z.2.1) := by
  have h₁ : ContDiff ℝ ∞ (fun z : ℝ × (Plane × ℝ) => G z.1 z.2.2) :=
    hg.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have h₂ : ContDiff ℝ ∞ (fun z : ℝ × (Plane × ℝ) => F z.1 z.2.2 z.2.1) :=
    hf.comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst)
  exact h₁.add h₂

private theorem slice_smooth {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (F : ℝ → D → H)
    (hf : ContDiff ℝ ∞ (fun z : ℝ × D => F z.1 z.2)) (r : ℝ) : ContDiff ℝ ∞ (F r) :=
  hf.comp ((contDiff_const (c := r)).prodMk contDiff_id)

theorem chart_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × (Plane × ℝ) => chart a L z.1 z.2) := by
  unfold chart
  exact smooth_sum (improved a L) (frame a L) (improved_smooth ha L) (frame_smooth ha L)

theorem chart_slice_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L r : ℝ) :
    ContDiff ℝ ∞ (chart a L r) :=
  slice_smooth (chart a L) (chart_smooth ha L) r

theorem chart_inj (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Set.InjOn (chart a L r)
      {z | EntireStem.Allowed a L r z.2 (frame a L r z.2 z.1)} := by
  intro z hz y hy he
  obtain ⟨hq,hn⟩ := EntireStem.inj ha hL hr hz hy he
  refine Prod.ext ?_ hq
  rw [hq] at hn
  exact (frame a L r y.2).injective hn

/-- For a stationary image, differentiate the actual frame and its
orthogonality relation. The vanishing station velocity then eliminates the
derivative of the moving frame. -/
theorem chart_stationary (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {X : ℝ → Plane} {Q : ℝ → ℝ} {x' : Plane} {q' : ℝ}
    (hx : HasDerivAt X x' t) (hq : HasDerivAt Q q' t)
    (hz : EntireStem.Allowed a L r (Q t) (frame a L r (Q t) (X t)))
    (hk : HasDerivAt (fun y => chart a L r (X y, Q y)) 0 t) : x' = 0 ∧ q' = 0 := by
  let F (s : ℝ) := (frame a L r s).toContinuousLinearMap
  have hf : ContDiff ℝ ∞ F :=
    slice_smooth (fun r s => (frame a L r s).toContinuousLinearMap) (frame_smooth_clm ha L) r
  have hg : ContDiff ℝ ∞ (improved a L r) :=
    slice_smooth (improved a L) (improved_smooth ha L) r
  obtain ⟨hd,hv⟩ := contDiff_infty_iff_deriv.mp hg
  have hf' := ((contDiff_infty_iff_deriv.mp hf).1 (Q t)).hasDerivAt
  have hv' := ((contDiff_infty_iff_deriv.mp hv).1 (Q t)).hasDerivAt
  have hn := (hf'.scomp t hq).clm_apply hx
  have ht := hn.inner ℝ (hv'.scomp t hq)
  have hzero : (fun y => ⟪(F ∘ Q) y (X y), (deriv (improved a L r) ∘ Q) y⟫) =
      (fun _ => (0 : ℝ)) := funext (fun y => frame_normal ha L r (Q y) (X y))
  rw [hzero] at ht
  have htan := ht.unique (hasDerivAt_const t (0 : ℝ))
  rw [real_inner_smul_right, add_comm] at htan
  have hker := (((hd (Q t)).hasDerivAt.scomp t hq).fun_add hn).unique hk
  obtain ⟨h1,h2⟩ := EntireStem.regular ha hL hr hz htan hker
  rw [h1, zero_smul, zero_apply, zero_add] at h2
  refine ⟨?_, h1⟩
  exact (injective_iff_map_eq_zero _).mp (frame a L r (Q t)).injective x' h2

theorem chart_regular (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {z : Plane × ℝ}
    (hz : EntireStem.Allowed a L r z.2 (frame a L r z.2 z.1)) :
    Function.Injective (fderiv ℝ (chart a L r) z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hx : HasDerivAt (fun t : ℝ => z.1 + t • w.1) w.1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const w.1).const_add z.1).congr_deriv (one_smul _ _)
  have hq : HasDerivAt (fun t : ℝ => z.2 + t * w.2) w.2 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const w.2).const_add z.2).congr_deriv (one_mul _)
  have h := ((chart_slice_smooth ha L r).differentiable (by simp) z).hasFDerivAt
  have hk := (h.comp_hasDerivAt_of_eq 0 (hx.prodMk hq) (by simp)).congr_deriv hw
  obtain ⟨hu,hv⟩ := chart_stationary ha hL hr hx hq (by simpa using hz) hk
  exact Prod.ext hu hv

end MarkedFrame
end

#print axioms MarkedFrame.frame_normal
#print axioms MarkedFrame.frame_smooth
#print axioms MarkedFrame.frame_range
#print axioms MarkedFrame.lift_det
#print axioms MarkedFrame.lift_smooth
#print axioms MarkedFrame.inner_rigid
#print axioms MarkedFrame.outer_fixed
#print axioms MarkedFrame.initial_fixed
#print axioms MarkedFrame.chart_smooth
#print axioms MarkedFrame.chart_inj
#print axioms MarkedFrame.chart_regular
