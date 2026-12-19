import Bend
import FullTube
import Endpoints
import LocalMove
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The explicit fourth finger in the two coordinate conventions.

* `point` takes the Euclidean space used by the normal map to the coordinates
  of the endpoint calculation. The centerlines agree as functions.
* A section parameter q measured from the moving sphere corresponds to
  parameter √3 s + q on the fixed centerline. The blend and cylinder have a
  common smooth radius, including at the largest width allowed in C1.
* The elbow is given by the meridional integrals of A4. The remainder of the
  old fourth plane is allowed in its entirety for pointwise exclusion.

* The smooth axial shortening carries the full post-bend source bijectively
  onto each new section profile. Its moving portion ends before station 3L.
* The final disk realizes the entire prescribed splice inside the closed
  terminal ball. Its single boundary circle and its exterior clearance are
  checked on the surface, including the difference between core and surface
  cuts.

These are local position, separation and incidence statements. They make no
assumptions on the parametrizations of the other three source disks beyond
the ones in LocalMove.lean.
-/

noncomputable section
namespace MarkedBendBridge

open Set Filter MarkedBend MarkedTips MarkedTips.Exterior MarkedClearance
open scoped Topology ContDiff RealInnerProductSpace

abbrev E := Step.Space

def point (X : E) : Point := ⟨X 0, X 1, X 2⟩
def signs (a : Fin 3 → ℝ) : Point := ⟨a 0, a 1, a 2⟩

variable {a : Fin 3 → ℝ} {L s r q t δ ε : ℝ} {X n : E}

theorem point_normSq (X : E) : normSq (point X) = ‖X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem point_distSq (X Y : E) : distSq (point X) (point Y) = ‖X - Y‖ ^ 2 :=
  point_normSq (X - Y)

theorem point_offset (X n : E) : distSq (point X) (point (X + n)) = ‖n‖ ^ 2 := by
  rw [dist_comm, point_distSq, add_sub_cancel_left]

theorem point_height (a : Fin 3 → ℝ) (X : E) :
    height (signs a) (point X) = ⟪X, WithLp.toLp 2 a⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [height, signs, point]

theorem signs_ok (ha : ∀ i, a i = -1 ∨ a i = 1) : Signs (signs a) := by
  have h (i : Fin 3) : |a i| = 1 := by rcases ha i with hi | hi <;> simp [hi]
  exact ⟨h 0, h 1, h 2⟩

theorem values : StepValues Cutoff.S :=
  ⟨Cutoff.admissible.range, fun t ht => (Cutoff.admissible.low t ht).1,
    fun t ht => (Cutoff.admissible.high t ht).1⟩

theorem point_raw (f : ℝ → ℝ) (a : Fin 3 → ℝ) (t : ℝ) :
    point (Step.raw f a t) = Exterior.raw f (signs a) t := by
  simp [point, signs, Step.raw, Step.phase, Exterior.raw, swing]

theorem point_turn (X : E) (q : ℝ) :
    point (q • (‖X‖⁻¹ • X)) = turn (point X) q := by
  rw [turn, point_normSq, Real.sqrt_sq (norm_nonneg _)]
  simp only [scale, point, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  congr 1 <;> ring

/-- Equality holds on the full parameter line, including both collars.
No sign or positivity hypotheses are needed for this identification. -/
theorem axis_eq (a : Fin 3 → ℝ) (L : ℝ) :
    point ∘ improved a L 1 = finalAxis L Cutoff.S (signs a) := by
  funext t
  simp only [Function.comp_apply, improved, Step.center, one_mul, Step.direction,
    point_turn, point_raw, finalAxis]

theorem final_bend (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) :
    FinalBend L (signs a) (point ∘ improved a L 1) := by
  rw [axis_eq]
  exact values.final_bend hL (signs_ok ha)

theorem radial (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) :
    Radial L (point ∘ improved a L 1) := (final_bend ha hL).radial

theorem exterior_axes (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L) :
    let A := axis L (point ∘ improved a L 1)
    InjOn A (domain L) ∧
    (∀ v ∈ domain L, OffDoubles L (signs a) (A v) ∧
      (L / 3) ^ 2 ≤ distSq (pole L) (A v) ∧
      (distSq (pole L) (A v) = (L / 3) ^ 2 ↔ v.2 = start L v.1)) ∧
    (∀ k, OffDoubles L (signs a) (A (k, stop L k)) ∧ OnBase L (signs a) (A (k, stop L k))) ∧
    (∀ v ∈ domain L, ∀ w ∈ domain L, v.1 ≠ w.1 →
      2 * (L / 3) ^ 2 ≤ distSq (A v) (A w)) := by
  rw [axis_eq]
  exact endpoint_axes hL values (signs_ok ha)

/-- The normal bundle remains embedded even when enlarged to cover the
blend and the elbow. These two parts need more than the cylindrical width. -/
theorem enlarged_embedding (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Icc (0 : ℝ) 1) (hε : ε ≤ L / 1000000) :
    Topology.IsEmbedding (Bend.tube (I := Ici 0) (v := deriv (improved a L r))
      (ε := 3 * ε) (improved a L r)) := by
  apply (improved_bend ha hL hr).tube_embedding
  linarith only [scale_margin hL hε]

/-- Uniformly in the bending time, all offsets in the enlarged normal disks
over t ≥ 3L are in the outer region. Normality is not needed for this bound. -/
theorem outer_region (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : 3 * L ≤ t) (hn : ‖n‖ ≤ 3 * ε) (s δ : ℝ) :
    let Y := improved a L r t + n
    Fourth L s δ ε (Y 0) (Y 1) (Y 2) := by
  have h := (improved_bend ha hL hr).radial t (show 0 ≤ t by linarith)
  have hoff (i : Fin 3) : |(improved a L r t + n) i - improved a L r t i| ≤ 3 * ε := by
    rw [PiLp.add_apply, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le n i).trans hn
  refine Fourth.outer (improved a L r t 0) (improved a L r t 1) (improved a L r t 2)
    ?_ (hoff 0) (hoff 1) (hoff 2)
  change 9 * L ^ 2 ≤ normSq (point (improved a L r t))
  rw [point_normSq, h]
  nlinarith only [(sq_le_sq₀ (by positivity) (by linarith)).mpr ht]

theorem tube_outer (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (x : Bend.DiskBundle (Ici 0) (deriv (improved a L r)) (3 * ε))
    (hx : 3 * L ≤ x.val.1) (s δ : ℝ) :
    let Y := Bend.tube (improved a L r) x
    Fourth L s δ ε (Y 0) (Y 1) (Y 2) :=
  outer_region ha hL hr hx x.property.2.2 s δ

/-! ## The rear collar as a smooth function of axial distance

In the fourth meridian, q = w − δ. The two ends in C2 become
q = δ − 4ε²/δ and q = δ − ε²/δ. The second inequality in
`rear_bounds` retains the factor 8 needed by Fourth.exit. -/

def cylinder (δ ε : ℝ) : ℝ := δ - ε ^ 2 / δ

def weight (δ ε q : ℝ) : ℝ :=
  Cutoff.S ((q - cut δ ε) / (cylinder δ ε - cut δ ε))

def rearRadius (δ ε q : ℝ) : ℝ :=
  (1 - weight δ ε q) * Real.sqrt (δ ^ 2 - q ^ 2) + weight δ ε q * ε

theorem cut_mul (hδ : 0 < δ) (ε : ℝ) :
    δ * cut δ ε = δ ^ 2 - 4 * ε ^ 2 := by
  unfold cut
  rw [mul_sub, mul_div_cancel₀ _ hδ.ne']
  ring

theorem cut_lower (hδ : 0 < δ) (hε : 0 ≤ ε) (hsmall : ε ≤ δ / 100) :
    99 * δ / 100 ≤ cut δ ε := by
  apply le_of_mul_le_mul_left _ hδ
  rw [cut_mul hδ]
  nlinarith only [(sq_le_sq₀ hε (by positivity)).mpr hsmall, sq_nonneg δ]

theorem cut_lt_cylinder (hδ : 0 < δ) (hε : 0 < ε) :
    cut δ ε < cylinder δ ε ∧ cylinder δ ε < δ := by
  unfold cut cylinder
  constructor
  · apply sub_lt_sub_left
    exact (div_lt_div_iff_of_pos_right hδ).mpr (by nlinarith only [sq_pos_of_pos hε])
  · exact sub_lt_self _ (by positivity)

theorem rear_spherical (hδ : 0 < δ) (hε : 0 < ε) (hq : q ≤ cut δ ε) :
    rearRadius δ ε q = Real.sqrt (δ ^ 2 - q ^ 2) := by
  have h := (Cutoff.admissible.low _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
    (sub_nonneg.mpr (cut_lt_cylinder hδ hε).1.le))).1
  simp [rearRadius, weight, h]

theorem rear_cylindrical (hδ : 0 < δ) (hε : 0 < ε) (hq : cylinder δ ε ≤ q) :
    rearRadius δ ε q = ε := by
  have h := (Cutoff.admissible.high _ ((one_le_div
    (sub_pos.mpr (cut_lt_cylinder hδ hε).1)).mpr (sub_le_sub hq le_rfl))).1
  simp [rearRadius, weight, h]

/-- The square root is harmless at and beyond the back pole since the
weight has already reached one on an open neighborhood. -/
theorem rear_smooth (hδ : 0 < δ) (hε : 0 < ε) (hq : -δ < q) :
    ContDiffAt ℝ ∞ (rearRadius δ ε) q := by
  rcases lt_or_ge q δ with h | h
  · have hs : 0 < δ ^ 2 - q ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < δ + q by linarith)]
    have hw : ContDiffAt ℝ ∞ (weight δ ε) q :=
      Cutoff.smooth.comp_contDiffAt q
        ((contDiffAt_id.sub contDiffAt_const).div_const _)
    exact ((contDiffAt_const.sub hw).mul
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hs.ne')).add (hw.mul contDiffAt_const)
  · apply (contDiffAt_const (c := ε)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ((cut_lt_cylinder hδ hε).2.trans_le h)] with u hu
    exact rear_cylindrical hδ hε (le_of_lt hu)

theorem rear_bounds (hδ : 0 < δ) (hε : 0 ≤ ε) (hq : cut δ ε ≤ q) :
    δ ^ 2 - 4 * ε ^ 2 ≤ δ * q ∧
      (rearRadius δ ε q) ^ 2 ≤ 8 * ε ^ 2 := by
  have hax := mul_le_mul_of_nonneg_left hq hδ.le
  rw [cut_mul hδ] at hax
  refine ⟨hax, ?_⟩
  have hq' : δ ^ 2 - q ^ 2 ≤ 8 * ε ^ 2 := by
    nlinarith only [hax, sq_nonneg (δ - q)]
  have hr := Real.sqrt_le_sqrt hq'
  have he : ε ≤ Real.sqrt (8 * ε ^ 2) := by
    apply Real.le_sqrt hε (by positivity) |>.mpr
    nlinarith only [sq_nonneg ε]
  have hw : weight δ ε q ∈ Icc (0 : ℝ) 1 := Cutoff.admissible.range _
  have h1 := sub_nonneg.mpr hw.2
  have hb : rearRadius δ ε q ≤ Real.sqrt (8 * ε ^ 2) := by
    unfold rearRadius
    linarith only [mul_le_mul_of_nonneg_left hr h1, mul_le_mul_of_nonneg_left he hw.1]
  have h0 : 0 ≤ rearRadius δ ε q := by
    unfold rearRadius
    exact add_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _)) (mul_nonneg hw.1 hε)
  exact (Real.le_sqrt h0 (by positivity)).mp hb

theorem rear_positive (hδ : 0 < δ) (hε : 0 < ε) (hsmall : ε ≤ δ / 100)
    (hq : cut δ ε ≤ q) : 0 < rearRadius δ ε q := by
  rcases lt_or_ge q (cylinder δ ε) with h | h
  · have hp : 0 < q := by linarith [cut_lower hδ hε.le hsmall]
    have hh := h.trans (cut_lt_cylinder hδ hε).2
    have hx : 0 < δ ^ 2 - q ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hp.le hδ.le).mpr hh)
    have hw : weight δ ε q ∈ Icc (0 : ℝ) 1 := Cutoff.admissible.range _
    have h1 := sub_nonneg.mpr hw.2
    unfold rearRadius
    rcases hw.1.eq_or_lt with he | he
    · rw [← he]
      simpa using Real.sqrt_pos.mpr hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (Real.sqrt_nonneg _)) (mul_pos he hε)
  · rw [rear_cylindrical hδ hε h]
    exact hε

theorem rear_width (hδ : 0 < δ) (hε : 0 ≤ ε) (hq : cut δ ε ≤ q)
    (hn : ‖n‖ ≤ rearRadius δ ε q) : ‖n‖ ≤ 3 * ε := by
  apply hn.trans
  exact le_of_sq_le_sq (by nlinarith only [(rear_bounds hδ hε hq).2, sq_nonneg ε])
    (by positivity)

/-! ## Moving the pole along the inner ray -/

def originAt (s : ℝ) : E := WithLp.toLp 2 (fun _ => s)
def dir (a : Fin 3 → ℝ) (r : ℝ) : E := Step.direction Cutoff.S a r
def station (s q : ℝ) : ℝ := Real.sqrt 3 * s + q

theorem dir_unit (ha : ∀ i, a i = -1 ∨ a i = 1) (r : ℝ) : ‖dir a r‖ = 1 := by
  obtain ⟨_, _, h⟩ := Cutoff.admissible.direction_bounds ha
  exact h.unit r

theorem dir_end (a : Fin 3 → ℝ) (i : Fin 3) : dir a 1 i = 1 / Real.sqrt 3 := by
  have he := Cutoff.admissible.final_inner a (L := 1) (q := 1) (by norm_num)
    (by norm_num) i
  rw [Cutoff.admissible.inner a (by norm_num) (by norm_num), one_smul] at he
  exact he

theorem dir_initial (ha : ∀ i, a i = -1 ∨ a i = 1) :
    dir a 0 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 a := by
  ext i
  have he := Cutoff.admissible.initial ha 1 1 i
  rw [Cutoff.admissible.inner a (by norm_num) (by norm_num), one_smul, one_mul] at he
  exact he

theorem signed_projection (ha : ∀ i, a i = -1 ∨ a i = 1) (X : E) :
    height (signs a) (point X) = Real.sqrt 3 * ⟪X, dir a 0⟫ := by
  rw [point_height, dir_initial ha, inner_smul_right,
    mul_inv_cancel_left₀ (by positivity : Real.sqrt 3 ≠ 0)]

theorem final_projection (a : Fin 3 → ℝ) (X : E) :
    ⟪X, dir a 1⟫ = diagProj (X 0) (X 1) (X 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [dir_end, diagProj]
  ring

theorem inner_tangent (a : Fin 3 → ℝ) (hL : 0 < L) (ht : t < 4 * L) (r : ℝ) :
    deriv (improved a L r) t = dir a r := by
  have he : improved a L r =ᶠ[𝓝 t] (fun u => u • dir a r) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact Cutoff.admissible.inner a hL (le_of_lt hu) r
  rw [he.deriv_eq, ((hasDerivAt_id' t).smul_const (dir a r)).deriv, one_smul]

theorem outer_ray (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (ht : 6 * L ≤ t) (r : ℝ) : improved a L r t = t • dir a 0 := by
  rw [dir_initial ha]
  ext i
  exact Cutoff.admissible.outer ha hL ht r i

theorem outer_tangent (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (ht : 6 * L < t) (r : ℝ) : deriv (improved a L r) t = dir a 0 := by
  have he : improved a L r =ᶠ[𝓝 t] (fun u => u • dir a 0) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact outer_ray ha hL (le_of_lt hu) r
  rw [he.deriv_eq, ((hasDerivAt_id' t).smul_const (dir a 0)).deriv, one_smul]

theorem station_bound (hL : 0 < L) (hs : s ≤ L) : Real.sqrt 3 * s < 2 * L := by
  have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 3)
  linarith only [h, mul_lt_mul_of_pos_right sqrt_three_bounds.2 hL, hL]

theorem origin_eq (a : Fin 3 → ℝ) (h : s = 0 ∨ r = 1) :
    (Real.sqrt 3 * s) • dir a r = originAt s := by
  rcases h with h | h
  · subst s
    ext i
    simp [originAt]
  · subst r
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, dir_end]
    change _ = s
    field_simp

theorem origin_norm (hs : 0 ≤ s) : ‖originAt s‖ = Real.sqrt 3 * s := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← point_normSq, mul_pow, Real.sq_sqrt (by norm_num)]
  change s ^ 2 + s ^ 2 + s ^ 2 = 3 * s ^ 2
  ring

theorem inner_center (a : Fin 3 → ℝ) (hL : 0 < L) (h : s = 0 ∨ r = 1)
    (ht : station s q ≤ 4 * L) :
    improved a L r (station s q) = originAt s + q • dir a r := by
  rw [improved, Cutoff.admissible.inner a hL ht r, station, add_smul]
  exact congrArg (· + q • dir a r) (origin_eq a h)

/-- q is the distance along the exit measured from the moving sphere center.
The absolute parameter at the fixed join is 3L, independently of s. -/
theorem moving_coord (a : Fin 3 → ℝ) (hL : 0 < L) (ht : station s q ≤ 4 * L)
    (n : E) (i : Fin 3) :
    (improved a L 1 (station s q) + n) i = s + q / Real.sqrt 3 + n i := by
  rw [inner_center a hL (Or.inr rfl) ht, PiLp.add_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, dir_end]
  change s + q * (1 / Real.sqrt 3) + n i = _
  ring

theorem moving_clearance (a : Fin 3 → ℝ) (hL : 0 < L) (ht : station s q ≤ 4 * L)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hsmall : ε ≤ δ / 100) (hq : cut δ ε ≤ q)
    (hn : ‖n‖ ≤ rearRadius δ ε q) (i : Fin 3) :
    s + δ / 2 < (improved a L 1 (station s q) + n) i := by
  have he : (n i) ^ 2 ≤ 8 * ε ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr
      ((PiLp.norm_apply_le n i).trans hn)).trans (rear_bounds hδ hε hq).2
  rw [moving_coord a hL ht n i]
  linarith only [exit_clearance hδ hε (by linarith) (rear_bounds hδ hε hq).1 he]

theorem moving_region (a : Fin 3 → ℝ) (hL : 0 < L) (ht : station s q ≤ 4 * L)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hq : cut δ ε ≤ q)
    (hn : ‖n‖ ≤ rearRadius δ ε q) :
    let Y := improved a L 1 (station s q) + n
    Fourth L s δ ε (Y 0) (Y 1) (Y 2) := by
  refine Fourth.exit q (n 0) (rear_bounds hδ hε hq).1 ?_ (moving_coord a hL ht n 0)
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr
    ((PiLp.norm_apply_le n 0).trans hn)).trans (rear_bounds hδ hε hq).2

/-- This also puts the actual exit in the endpoint cylinder, in coordinates
centered at the pole. The predicate A can impose any further restrictions. -/
theorem moving_splice (a : Fin 3 → ℝ) (hL : 0 < L) (ht : station s q ≤ 4 * L)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hq : cut δ ε ≤ q)
    (hn : ‖n‖ ≤ rearRadius δ ε q) (A : Patch) :
    let Y := improved a L 1 (station s q) + n
    A (Y 0 - s) (Y 1 - s) (Y 2 - s) →
    spliceBubble δ ε A (Y 0 - s) (Y 1 - s) (Y 2 - s) := by
  intro Y hA
  refine Or.inr ⟨hA, q, hq, ?_⟩
  have hi (i : Fin 3) : Y i - s - coord q = n i := by
    rw [show Y i = _ from moving_coord a hL ht n i, coord]
    ring
  rw [hi, hi, hi]
  change normSq (point n) ≤ (3 * ε) ^ 2
  rw [point_normSq]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (rear_width hδ hε hq hn)

/-- The width is constant on a collar containing the fixed join at t = 3L. -/
theorem join_cylinder (hL : 0 < L) (hs : s ≤ L) (hε : 0 < ε)
    (ht : 5 * L / 2 ≤ station s q) : rearRadius (L / 10000) ε q = ε := by
  apply rear_cylindrical (by positivity) hε
  unfold station at ht
  linarith only [ht, station_bound hL hs, (cut_lt_cylinder (show 0 < L / 10000 by positivity) hε).2,
    hL]

/-! ## The fourth foot

The chosen angle is constant on the first and last quarters of the elbow.
The integrals set its initial radius to ε and its final station to 20L.
They allow an actual collar overlap with the straight cylinder and plane. -/

def angle (t : ℝ) : ℝ := (Real.pi / 2) * Cutoff.S (2 * t - 1 / 2)
def elbowRadius (ε t : ℝ) : ℝ := ε + ε * ∫ u in (0 : ℝ)..t, Real.sin (angle u)
def elbowStation (L ε t : ℝ) : ℝ := 20 * L - ε * ∫ u in t..1, Real.cos (angle u)

theorem angle_smooth : ContDiff ℝ ∞ angle := by
  have h := Cutoff.smooth
  unfold angle
  fun_prop

theorem angle_nonneg (t : ℝ) : 0 ≤ Real.sin (angle t) ∧ 0 ≤ Real.cos (angle t) := by
  have hp : 0 < Real.pi / 2 := by positivity
  have hw := Cutoff.admissible.range (2 * t - 1 / 2)
  have h0 : 0 ≤ angle t := mul_nonneg hp.le hw.1
  have h1 : angle t ≤ Real.pi / 2 := mul_le_of_le_one_right hp.le hw.2
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩⟩

theorem elbow_velocity (L ε t : ℝ) :
    HasDerivAt (elbowRadius ε) (ε * Real.sin (angle t)) t ∧
    HasDerivAt (elbowStation L ε) (ε * Real.cos (angle t)) t := by
  have hs := angle_smooth.sin.continuous
  have hc := angle_smooth.cos.continuous
  have hx := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 t)
    (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt
  have hy := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t 1)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨(hx.const_mul ε).const_add ε, ?_⟩
  simpa only [mul_neg, neg_neg] using! (hy.const_mul ε).const_sub (20 * L)

theorem elbow_smooth (L ε : ℝ) :
    ContDiff ℝ ∞ (elbowRadius ε) ∧ ContDiff ℝ ∞ (elbowStation L ε) := by
  have h := elbow_velocity L ε
  constructor
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (h t).1.differentiableAt, ?_⟩
    rw [show deriv (elbowRadius ε) = _ from funext fun t => (h t).1.deriv]
    exact contDiff_const.mul angle_smooth.sin
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (h t).2.differentiableAt, ?_⟩
    rw [show deriv (elbowStation L ε) = _ from funext fun t => (h t).2.deriv]
    exact contDiff_const.mul angle_smooth.cos

theorem elbow_order (L : ℝ) (hε : 0 < ε) :
    StrictMono (fun t => elbowRadius ε t + elbowStation L ε t) := by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨hx, hy⟩ := elbow_velocity L ε t
  change 0 < deriv (elbowRadius ε + elbowStation L ε) t
  rw [(hx.add hy).deriv, ← mul_add]
  apply mul_pos hε
  obtain ⟨hs, hc⟩ := angle_nonneg t
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_add]
    nlinarith only [hc, h, Real.sin_sq_add_cos_sq (angle t)]
  · exact add_pos_of_pos_of_nonneg h hc

theorem elbow_simple (L : ℝ) (hε : 0 < ε) :
    Function.Injective (fun t => (elbowRadius ε t, elbowStation L ε t)) := by
  intro u v h
  apply (elbow_order L hε).injective
  exact congrArg (fun z : ℝ × ℝ => z.1 + z.2) h

theorem elbow_bounds (L : ℝ) (hε : 0 ≤ ε) (ht : t ∈ Icc (0 : ℝ) 1) :
    ε ≤ elbowRadius ε t ∧ elbowRadius ε t ≤ 2 * ε ∧
    20 * L - ε ≤ elbowStation L ε t ∧ elbowStation L ε t ≤ 20 * L := by
  have hs : 0 ≤ ∫ u in (0 : ℝ)..t, Real.sin (angle u) :=
    intervalIntegral.integral_nonneg ht.1 (fun u _ => (angle_nonneg u).1)
  have hc : 0 ≤ ∫ u in t..1, Real.cos (angle u) :=
    intervalIntegral.integral_nonneg ht.2 (fun u _ => (angle_nonneg u).2)
  have hs' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := 1) (f := fun u => Real.sin (angle u))
    (fun u _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hc' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t) (b := 1) (C := 1) (f := fun u => Real.cos (angle u))
    (fun u _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, abs_of_nonneg hs, sub_zero, abs_of_nonneg ht.1, one_mul] at hs'
  rw [Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg (sub_nonneg.mpr ht.2), one_mul] at hc'
  unfold elbowRadius elbowStation
  exact ⟨le_add_of_nonneg_right (mul_nonneg hε hs), by
    linarith only [mul_le_of_le_one_right hε (hs'.trans ht.2)],
    sub_le_sub_left (mul_le_of_le_one_right hε (hc'.trans (by linarith [ht.1]))) _,
    sub_le_self _ (mul_nonneg hε hc)⟩

theorem elbow_first_collar (ε : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    elbowRadius ε t = ε := by
  have h : (∫ u in (0 : ℝ)..t, Real.sin (angle u)) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    simp only [angle, (Cutoff.admissible.low (2 * u - 1 / 2) (by linarith [hu.2, ht.2])).1,
      mul_zero, Real.sin_zero]
  simp [elbowRadius, h]

theorem elbow_last_collar (L ε : ℝ) (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    elbowStation L ε t = 20 * L := by
  have h : (∫ u in t..1, Real.cos (angle u)) = ∫ _ in t..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.2]
    intro u hu
    simp only [angle, (Cutoff.admissible.high (2 * u - 1 / 2) (by linarith [hu.1, ht.1])).1,
      mul_one, Real.cos_pi_div_two]
  simp [elbowStation, h]

theorem normal_height (ha : ∀ i, a i = -1 ∨ a i = 1) (hn : ⟪n, dir a 0⟫ = 0)
    (t : ℝ) : height (signs a) (point (t • dir a 0 + n)) = t * Real.sqrt 3 := by
  rw [signed_projection ha, inner_add_left, hn, real_inner_smul_left, real_inner_self_eq_norm_sq,
    dir_unit ha, one_pow, mul_one, add_zero, mul_comm]

theorem plane_region (ha : ∀ i, a i = -1 ∨ a i = 1)
    (h : 19 * L ≤ height (signs a) (point X)) (s δ ε : ℝ) :
    Fourth L s δ ε (X 0) (X 1) (X 2) :=
  Fourth.base (a 0) (a 1) (a 2) (signs_ok ha).1.le
    (signs_ok ha).2.1.le (signs_ok ha).2.2.le h

theorem elbow_region (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (hε : 0 ≤ ε) (hsmall : ε ≤ L / 1000000) (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : ⟪n, dir a 0⟫ = 0) (s δ : ℝ) :
    let Y := elbowStation L ε t • dir a 0 + n
    Fourth L s δ ε (Y 0) (Y 1) (Y 2) := by
  apply plane_region ha
  rw [normal_height ha hn]
  have hb := (elbow_bounds L hε ht).2.2.1
  have hp : 0 < elbowStation L ε t := by linarith
  linarith only [hb, hsmall, hL, mul_lt_mul_of_pos_left sqrt_three_bounds.1 hp]

/-! ## One fourth disk in normal coordinates

Here t is the absolute station on the centerline, including negative
stations on the front of the sphere. Only the cap and shaft use q measured
from the moving center. Shared seam circles have exactly the same (t,n)
coordinate on either side. -/

inductive Section (L s ε t R : ℝ) : Prop
  | cap (q : ℝ) (ht : t = station s q) (hq : q ≤ cut (L / 10000) ε)
      (hR : q ^ 2 + R ^ 2 = (L / 10000) ^ 2)
  | shaft (q : ℝ) (ht : t = station s q) (hq : cut (L / 10000) ε ≤ q)
      (hu : t ≤ elbowStation L ε 0) (hR : R = rearRadius (L / 10000) ε q)
  | elbow (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (ht : t = elbowStation L ε u) (hR : R = elbowRadius ε u)
  | plane (ht : t = 20 * L) (hlo : elbowRadius ε 1 ≤ R) (hhi : R ≤ L)

abbrev Slice (a : Fin 3 → ℝ) (L r s ε : ℝ) :=
  {p : ℝ × E // Section L s ε p.1 ‖p.2‖ ∧ ⟪p.2, deriv (improved a L r) p.1⟫ = 0}

def locate (p : Slice a L r s ε) : E := improved a L r p.val.1 + p.val.2

theorem inner_geometry (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (h : s = 0 ∨ r = 1) (ht : station s q < 4 * L)
    (hn : ⟪n, deriv (improved a L r) (station s q)⟫ = 0) :
    let Y := improved a L r (station s q) + n - originAt s
    ‖Y‖ ^ 2 = q ^ 2 + ‖n‖ ^ 2 ∧ ⟪Y, dir a r⟫ = q := by
  rw [inner_tangent a hL ht r] at hn
  dsimp only
  rw [inner_center a hL h ht.le, add_assoc, add_sub_cancel_left]
  constructor
  · rw [norm_add_sq_real, norm_smul, dir_unit ha r, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm, inner_smul_right, hn]
    ring
  · rw [inner_add_left, hn, real_inner_smul_left, real_inner_self_eq_norm_sq, dir_unit ha]
    ring

theorem scale_conditions (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) :
    0 < L ∧ 0 < L / 10000 ∧ ε ≤ (L / 10000) / 100 := by
  constructor
  · linarith [he.1, he.2]
  · exact ⟨by linarith [he.1, he.2], by linarith [he.2]⟩

theorem Section.limits (he : ε ∈ Ioc (0 : ℝ) (L / 1000000))
    (hs : s ∈ Icc 0 L) (hm : Section L s ε t ‖n‖) :
    -(L / 10000) ≤ t ∧ t ≤ 20 * L ∧ ‖n‖ ≤ L ∧ (t ≤ 10 * L → ‖n‖ ≤ L / 10000) := by
  obtain ⟨hL, hδ, he'⟩ := scale_conditions he
  have h0 := mul_nonneg (Real.sqrt_nonneg 3) hs.1
  have h1 := station_bound hL hs.2
  cases hm with
  | cap q ht _ hR =>
    have hq : |q| ≤ L / 10000 :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖n‖]) hδ.le
    have hn := le_of_sq_le_sq (by linarith [sq_nonneg q] : ‖n‖ ^ 2 ≤ (L / 10000) ^ 2) hδ.le
    unfold station at ht
    exact ⟨by linarith [(abs_le.mp hq).1], by linarith [(abs_le.mp hq).2],
      by linarith, fun _ => hn⟩
  | shaft q ht hq hu hR =>
    have hc := cut_lower hδ he.1.le he'
    have hw := rear_width hδ he.1.le hq hR.le
    have hb := (elbow_bounds L he.1.le (left_mem_Icc.mpr zero_le_one)).2.2.2
    unfold station at ht
    exact ⟨by linarith, hu.trans hb, by linarith [he.2], fun _ => by linarith [he.2]⟩
  | elbow u hu ht hR =>
    obtain ⟨_, hw, hlow, hhi⟩ := elbow_bounds L he.1.le hu
    exact ⟨by linarith [he.2], ht.le.trans hhi, by linarith [he.2], fun _ => by linarith [he.2]⟩
  | plane ht _ hR =>
    exact ⟨by linarith, ht.le, hR, fun _ => by linarith⟩

theorem slice_allowed (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (p : Slice a L r s ε) : EntireStem.Allowed a L r p.val.1 p.val.2 := by
  obtain ⟨ht, _, hw, hthin⟩ := Section.limits he hs p.property.1
  exact ⟨ht, hw, hthin, p.property.2⟩

theorem slice_injective (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc 0 L) :
    Function.Injective (locate (a := a) (L := L) (r := r) (s := s) (ε := ε)) := by
  intro p p' hpp
  obtain ⟨ht, hn⟩ := EntireStem.inj ha (scale_conditions he).1 hr
    (slice_allowed he hs p) (slice_allowed he hs p') hpp
  exact Subtype.ext (Prod.ext ht hn)

/-- During rotation the exit need not be in the positive octant.
The stationary planes only require the fourth patch to avoid zero. -/
theorem bending_avoids_zero (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hr : r ∈ Icc (0 : ℝ) 1)
    (p : Slice a L r 0 ε) : locate p ≠ 0 := by
  obtain ⟨hL, hδ, he'⟩ := scale_conditions he
  apply EntireStem.misses_zero ha hL hr (slice_allowed he (left_mem_Icc.mpr hL.le) p)
  intro hz hn
  have hm := p.property.1
  rw [hz, hn, norm_zero] at hm
  cases hm with
  | cap q ht _ hR =>
    simp only [station, mul_zero, zero_add] at ht
    rw [← ht] at hR
    nlinarith only [hR, sq_pos_of_pos hδ]
  | shaft q ht hq _ _ =>
    simp only [station, mul_zero, zero_add] at ht
    linarith [cut_lower hδ he.1.le he']
  | elbow u hu ht _ =>
    linarith [(elbow_bounds L he.1.le hu).2.2.1, he.2]
  | plane ht _ _ => linarith

/-- Exact coverage for every allowed graph height and the entire fourth
source, including the part of the old fourth plane out to the chosen rim. -/
theorem section_fourth (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hm : Section L s ε t ‖n‖) (hn : ⟪n, deriv (improved a L 1) t⟫ = 0) :
    let Y := improved a L 1 t + n
    Fourth L s (L / 10000) ε (Y 0) (Y 1) (Y 2) := by
  obtain ⟨hL, hδ, _⟩ := scale_conditions he
  cases hm with
  | cap q ht hq hR =>
    subst t
    have hb : station s q < 4 * L := by
      unfold station
      linarith [station_bound hL hs.2, (cut_lt_cylinder hδ he.1).1, (cut_lt_cylinder hδ he.1).2]
    have hh := (inner_geometry ha hL (Or.inr rfl) hb hn).1.trans hR
    rw [← point_normSq] at hh
    exact Fourth.sphere hh
  | shaft q ht hq _ hR =>
    subst t
    rcases le_or_gt (station s q) (3 * L) with hb | hb
    · exact moving_region a hL (by linarith : station s q ≤ 4 * L) hδ he.1.le hq hR.le
    · exact outer_region ha hL (right_mem_Icc.mpr zero_le_one) hb.le
        (rear_width hδ he.1.le hq hR.le) s _
  | elbow u hu ht _ =>
    subst t
    have hb : 6 * L < elbowStation L ε u := by
      linarith only [(elbow_bounds L he.1.le hu).2.2.1, he.2, hL]
    rw [outer_tangent ha hL hb] at hn
    rw [outer_ray ha hL hb.le]
    exact elbow_region ha hL he.1.le he.2 hu hn s _
  | plane ht _ _ =>
    subst t
    have hb : 6 * L < 20 * L := by linarith
    rw [outer_tangent ha hL hb] at hn
    rw [outer_ray ha hL hb.le]
    apply plane_region ha
    rw [normal_height ha hn]
    linarith only [mul_lt_mul_of_pos_left sqrt_three_bounds.1 hL, hL]

theorem slice_fourth (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (p : Slice a L 1 s ε) :
    Fourth L s (L / 10000) ε (locate p 0) (locate p 1) (locate p 2) :=
  section_fourth ha he hs p.property.1 p.property.2

theorem no_common_point (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    {P₁ P₂ P₃ : ℝ → ℝ → Prop}
    (h₁ : FixedFoot.Motion (L / 100) s P₁) (h₂ : FixedFoot.Motion (L / 100) s P₂)
    (h₃ : FixedFoot.Motion (L / 100) s P₃) (p : Slice a L 1 s ε) :
    ¬ MarkedGraph.Triple P₁ P₂ P₃ (s - locate p 0) (s - locate p 1) (s - locate p 2) := by
  intro ht
  exact FixedFoot.no_common_point (scale_conditions he).1 hs.2 he.1.le he.2
    h₁ h₂ h₃ ht (slice_fourth ha he hs p)

/-! ## A smooth shortening with a fixed outer collar

Use a normalized primitive in the dimensionless parameter t/L. The
plateau has length 5/2, so the slope bound does not need the value of
the integral in either transition. -/

namespace Shorten

def bump (z : ℝ) := Cutoff.S (8 * z - 1) * Cutoff.S (23 - 8 * z)
def primitive (z : ℝ) := ∫ x in (0 : ℝ)..z, bump x
def mass := primitive 3

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  have h := Cutoff.smooth
  unfold bump
  fun_prop

theorem bump_range (z : ℝ) : bump z ∈ Icc (0 : ℝ) 1 := by
  have ha := Cutoff.admissible.range (8 * z - 1)
  have hb := Cutoff.admissible.range (23 - 8 * z)
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

theorem primitive_deriv (z : ℝ) : HasDerivAt primitive (bump z) z :=
  intervalIntegral.integral_hasDerivAt_right (bump_smooth.continuous.intervalIntegrable 0 z)
    (bump_smooth.continuous.stronglyMeasurableAtFilter _ _) bump_smooth.continuous.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (primitive_deriv z).differentiableAt, ?_⟩
  rw [show deriv primitive = bump from funext fun z => (primitive_deriv z).deriv]
  exact bump_smooth

theorem primitive_mono : Monotone primitive :=
  monotone_of_deriv_nonneg (fun z => (primitive_deriv z).differentiableAt)
    fun z => by rw [(primitive_deriv z).deriv]; exact (bump_range z).1

private theorem increment {x y c : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Ioo x y, bump z = c) : primitive y - primitive x = c * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope primitive bump hxy
    primitive_smooth.continuous.continuousOn (fun x _ => primitive_deriv x)
  rwa [h z hz, eq_div_iff (sub_pos.mpr hxy).ne', eq_comm] at he

theorem primitive_low {z : ℝ} (hz : z ≤ 1 / 8) : primitive z = 0 := by
  have hconst : ∀ y ≤ 1 / 8, primitive y = primitive (1 / 8) := by
    intro y hy
    have h := increment hy (c := 0) fun u hu => by
      rw [bump, (Cutoff.admissible.low _ (by linarith [hu.2] : 8 * u - 1 ≤ 0)).1, zero_mul]
    linarith only [h]
  exact (hconst z hz).trans ((hconst 0 (by norm_num)).symm.trans intervalIntegral.integral_same)

theorem primitive_high {z : ℝ} (hz : 23 / 8 ≤ z) : primitive z = mass := by
  have hconst : ∀ y ≥ 23 / 8, primitive y = primitive (23 / 8) := by
    intro y hy
    have h := increment hy (c := 0) fun u hu => by
      rw [bump, (Cutoff.admissible.low _ (by linarith [hu.1] : 23 - 8 * u ≤ 0)).1, mul_zero]
    linarith only [h]
  exact (hconst z hz).trans (hconst 3 (by norm_num)).symm

theorem mass_lower : 5 / 2 ≤ mass := by
  have h := increment (by norm_num : (1 : ℝ) / 4 ≤ 11 / 4) (c := 1) fun u hu => by
    rw [bump, (Cutoff.admissible.high _ (by linarith [hu.1] : 1 ≤ 8 * u - 1)).1,
      (Cutoff.admissible.high _ (by linarith [hu.2] : 1 ≤ 23 - 8 * u)).1, one_mul]
  unfold mass
  linarith only [h, primitive_low (by norm_num : (0 : ℝ) ≤ 1 / 8),
    primitive_mono (by norm_num : (0 : ℝ) ≤ 1 / 4),
    primitive_mono (by norm_num : (11 : ℝ) / 4 ≤ 3)]

theorem mass_pos : 0 < mass := by linarith only [mass_lower]

def taper (L t : ℝ) : ℝ := 1 - primitive (t / L) / mass
def move (L s t : ℝ) : ℝ := t + Real.sqrt 3 * s * taper L t

theorem taper_smooth (L : ℝ) : ContDiff ℝ ∞ (taper L) :=
  contDiff_const.sub ((primitive_smooth.comp (contDiff_id.div_const L)).div_const mass)

theorem move_smooth (L : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => move L z.1 z.2) := by
  unfold move
  exact contDiff_snd.add ((contDiff_const.mul contDiff_fst).mul
    ((taper_smooth L).comp contDiff_snd))

theorem taper_deriv (L t : ℝ) :
    HasDerivAt (taper L) (-(bump (t / L) * (1 / L) / mass)) t :=
  (((primitive_deriv _).comp t ((hasDerivAt_id' t).div_const L)).div_const mass).const_sub 1

theorem taper_slope (hL : 0 < L) (t : ℝ) :
    -(2 / (5 * L)) ≤ deriv (taper L) t ∧ deriv (taper L) t ≤ 0 := by
  rw [(taper_deriv L t).deriv]
  obtain ⟨h0, h1⟩ := bump_range (t / L)
  constructor
  · apply neg_le_neg
    have hp := mass_pos
    field_simp
    linarith only [mass_lower, h1]
  · exact neg_nonpos.mpr (div_nonneg (mul_nonneg h0 (by positivity)) mass_pos.le)

theorem move_deriv (L s t : ℝ) :
    HasDerivAt (move L s) (1 + Real.sqrt 3 * s * deriv (taper L) t) t := by
  rw [(taper_deriv L t).deriv]
  exact (hasDerivAt_id' t).add ((taper_deriv L t).const_mul _)

theorem move_lower (hL : 0 < L) (hs : s ∈ Icc 0 L) (t : ℝ) :
    1 - 2 * Real.sqrt 3 / 5 ≤ deriv (move L s) t := by
  rw [(move_deriv L s t).deriv]
  have h1 := mul_le_mul_of_nonneg_left (taper_slope hL t).1
    (mul_nonneg (Real.sqrt_nonneg 3) hs.1)
  have h2 : Real.sqrt 3 * s * (2 / (5 * L)) ≤ 2 * Real.sqrt 3 / 5 := by
    field_simp
    exact hs.2
  linarith only [h1, h2]

theorem move_strict (hL : 0 < L) (hs : s ∈ Icc 0 L) : StrictMono (move L s) := by
  apply strictMono_of_deriv_pos
  intro t
  linarith only [move_lower hL hs t, sqrt_three_bounds.2]

theorem move_first (hL : 0 < L) (ht : t ≤ L / 8) (s : ℝ) :
    move L s t = station s t := by
  have hz : t / L ≤ 1 / 8 := (div_le_iff₀ hL).mpr (by linarith)
  rw [move, taper, primitive_low hz, zero_div, sub_zero, mul_one, station, add_comm]

theorem move_last (hL : 0 < L) (ht : 23 * L / 8 ≤ t) (s : ℝ) :
    move L s t = t := by
  have hz : 23 / 8 ≤ t / L := (le_div_iff₀ hL).mpr (by linarith)
  rw [move, taper, primitive_high hz, div_self mass_pos.ne', sub_self, mul_zero, add_zero]

theorem move_zero (L t : ℝ) : move L 0 t = t := by simp [move]

theorem move_tangent (a : Fin 3 → ℝ) (hL : 0 < L) (hs : s ∈ Icc 0 L) (t : ℝ) :
    deriv (improved a L 1) (move L s t) = deriv (improved a L 1) t := by
  rcases le_or_gt (3 * L) t with h | h
  · rw [move_last hL (by linarith) s]
  have ht := (move_strict hL hs) h
  rw [move_last hL (by linarith : 23 * L / 8 ≤ 3 * L)] at ht
  rw [inner_tangent a hL (by linarith : move L s t < 4 * L),
    inner_tangent a hL (by linarith : t < 4 * L)]

theorem move_pos (hL : 0 < L) (hs : s ∈ Icc 0 L) (t : ℝ) :
    0 < deriv (move L s) t := by
  linarith only [move_lower hL hs t, sqrt_three_bounds.2]

theorem move_compare (hL : 0 < L) (hs : s ∈ Icc 0 L) (t : ℝ) :
    (Real.sqrt 3 * s < move L s t ↔ 0 < t) ∧
    (move L s t < 3 * L ↔ t < 3 * L) := by
  have h0 : move L s 0 = Real.sqrt 3 * s := by
    rw [move_first hL (by positivity : 0 ≤ L / 8), station, add_zero]
  have h3 := move_last hL (by linarith : 23 * L / 8 ≤ 3 * L) s
  constructor
  · exact h0 ▸ (move_strict hL hs).lt_iff_lt (a := 0) (b := t)
  · simpa only [h3] using (move_strict hL hs).lt_iff_lt (a := t) (b := 3 * L)

theorem move_surjective (hL : 0 < L) (s : ℝ) : Function.Surjective (move L s) := by
  intro y
  rcases le_or_gt y (station s (L / 8)) with hy | hy
  · refine ⟨y - Real.sqrt 3 * s, ?_⟩
    unfold station at hy
    rw [move_first hL (by linarith), station]
    ring
  rcases le_or_gt (3 * L) y with hy' | hy'
  · exact ⟨y, move_last hL (by linarith) s⟩
  have hc : Continuous (move L s) := continuous_iff_continuousAt.mpr
    fun u => (move_deriv L s u).continuousAt
  have hmem : y ∈ Icc (move L s (L / 8)) (move L s (3 * L)) := by
    rw [move_first hL le_rfl, move_last hL (by linarith)]
    exact ⟨hy.le, hy'.le⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : L / 8 ≤ 3 * L) hc.continuousOn hmem
  exact ⟨u, hu⟩

private theorem move_order (hL : 0 < L) (hs : s ∈ Icc 0 L)
    {u : ℝ} (hu : u ≤ L / 8) (t : ℝ) :
    (u ≤ move L s t - Real.sqrt 3 * s ↔ u ≤ t) ∧
    (move L s t - Real.sqrt 3 * s ≤ u ↔ t ≤ u) := by
  have hm := move_strict hL hs
  have h1 := hm.le_iff_le (a := u) (b := t)
  have h2 := hm.le_iff_le (a := t) (b := u)
  rw [move_first hL hu, station] at h1 h2
  exact ⟨by rw [← h1]; constructor <;> intro <;> linarith,
    by rw [← h2]; constructor <;> intro <;> linarith⟩

theorem move_radius (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L) (t : ℝ) :
    rearRadius (L / 10000) ε (move L s t - Real.sqrt 3 * s) =
    rearRadius (L / 10000) ε t := by
  obtain ⟨hL, hδ, _⟩ := scale_conditions he
  rcases le_or_gt t (L / 8) with h | h
  · rw [move_first hL h, station, add_sub_cancel_left]
  have hc : cylinder (L / 10000) ε ≤ L / 8 := by
    linarith only [(cut_lt_cylinder hδ he.1).2, hL]
  rw [rear_cylindrical hδ he.1 ((move_order hL hs hc t).1.mpr (hc.trans h.le)),
    rear_cylindrical hδ he.1 (hc.trans h.le)]

private theorem move_eq (hL : 0 < L) (hs : s ∈ Icc 0 L)
    {u : ℝ} (hu : 23 * L / 8 ≤ u) (t : ℝ) : move L s t = u ↔ t = u := by
  simpa only [move_last hL hu] using (move_strict hL hs).injective.eq_iff (a := t) (b := u)

/-- The same scalar meridian describes all slices. In particular the map
covers the new cylinder down to both its prescribed seams. -/
theorem move_section (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (t R : ℝ) : Section L s ε (move L s t) R ↔ Section L 0 ε t R := by
  obtain ⟨hL, hδ, _⟩ := scale_conditions he
  have hc : cut (L / 10000) ε ≤ L / 8 := by
    linarith only [(cut_lt_cylinder hδ he.1).1, (cut_lt_cylinder hδ he.1).2, hL]
  have hj {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 23 * L / 8 ≤ elbowStation L ε u := by
    linarith only [(elbow_bounds L he.1.le hu).2.2.1, he.2, hL]
  have ht0 : move L s t ≤ elbowStation L ε 0 ↔ t ≤ elbowStation L ε 0 := by
    simpa only [move_last hL (hj (left_mem_Icc.mpr zero_le_one))] using
      (move_strict hL hs).le_iff_le (a := t) (b := elbowStation L ε 0)
  have hp : 23 * L / 8 ≤ 20 * L := by linarith
  have hq : t = station 0 t := by simp [station]
  have hrel : move L s t = station s (move L s t - Real.sqrt 3 * s) := by
    unfold station
    ring
  constructor
  · intro h
    cases h with
    | cap q ht hcut hR =>
      have ht' : t ≤ cut (L / 10000) ε := (move_order hL hs hc t).2.mp (by
        rw [ht, station, add_sub_cancel_left]; exact hcut)
      rw [move_first hL (ht'.trans hc), station, station] at ht
      have heq := add_left_cancel ht
      exact .cap t hq ht' (by rw [heq]; exact hR)
    | shaft q ht hcut hu hR =>
      have heq : q = move L s t - Real.sqrt 3 * s := by
        rw [ht, station, add_sub_cancel_left]
      rw [heq] at hcut hR
      rw [move_radius he hs t] at hR
      exact .shaft t hq ((move_order hL hs hc t).1.mp hcut) (ht0.mp hu) hR
    | elbow u hu ht hR => exact .elbow u hu ((move_eq hL hs (hj hu) t).mp ht) hR
    | plane ht hlo hhi => exact .plane ((move_eq hL hs hp t).mp ht) hlo hhi
  · intro h
    cases h with
    | cap q ht hcut hR =>
      simp only [station, mul_zero, zero_add] at ht
      subst q
      exact .cap t (move_first hL (hcut.trans hc) s) hcut hR
    | shaft q ht hcut hu hR =>
      simp only [station, mul_zero, zero_add] at ht
      subst q
      exact .shaft _ hrel ((move_order hL hs hc t).1.mpr hcut) (ht0.mpr hu)
        (hR.trans (move_radius he hs t).symm)
    | elbow u hu ht hR => exact .elbow u hu ((move_eq hL hs (hj hu) t).mpr ht) hR
    | plane ht hlo hhi => exact .plane ((move_eq hL hs hp t).mpr ht) hlo hhi

def shift (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (p : Slice a L 1 0 ε) : Slice a L 1 s ε :=
  ⟨(move L s p.val.1, p.val.2), (move_section he hs _ _).mpr p.property.1, by
    dsimp only
    rw [move_tangent a (scale_conditions he).1 hs]
    exact p.property.2⟩

theorem shift_bijective (a : Fin 3 → ℝ) (he : ε ∈ Ioc (0 : ℝ) (L / 1000000))
    (hs : s ∈ Icc 0 L) : Function.Bijective (shift (a := a) he hs) := by
  have hL := (scale_conditions he).1
  constructor
  · intro p p' hh
    exact Subtype.ext (Prod.ext ((move_strict hL hs).injective
      (congrArg (fun z => z.val.1) hh)) (congrArg (fun z => z.val.2) hh))
  · rintro ⟨⟨t,n⟩, hm, hn⟩
    obtain ⟨u,rfl⟩ := move_surjective hL s t
    dsimp only at hm hn
    rw [move_tangent a hL hs] at hn
    exact ⟨⟨(u,n), (move_section he hs u _).mp hm, hn⟩, rfl⟩

/-- A fixed source throughout the graph stage. The map is the restriction
of the smooth ambient formula in the next theorem. -/
def carry (s : ℝ) (p : Slice a L 1 0 ε) : E := improved a L 1 (move L s p.val.1) + p.val.2

theorem carry_smooth (ha : ∀ i, a i = -1 ∨ a i = 1) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × E => improved a L 1 (move L z.1 z.2.1) + z.2.2) := by
  have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ × E => move L z.1 z.2.1) :=
    (move_smooth L).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact ((improved_smooth ha L).comp (contDiff_const.prodMk hm)).add
    (contDiff_snd.comp contDiff_snd)

theorem carry_injective (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L) :
    Function.Injective (carry (a := a) (L := L) (ε := ε) s) :=
  (slice_injective ha he (right_mem_Icc.mpr zero_le_one) hs).comp (shift_bijective a he hs).1

theorem carry_fourth (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L) (p : Slice a L 1 0 ε) :
    Fourth L s (L / 10000) ε (carry s p 0) (carry s p 1) (carry s p 2) :=
  slice_fourth ha he hs (shift he hs p)

theorem carry_initial (p : Slice a L 1 0 ε) : carry 0 p = locate p := by
  rw [carry, move_zero]; rfl

theorem carry_fixed (hL : 0 < L) (p : Slice a L 1 0 ε) (hp : 23 * L / 8 ≤ p.val.1)
    (s : ℝ) : carry s p = locate p := by
  rw [carry, move_last hL hp]; rfl

theorem carry_translates (hL : 0 < L) (hs : s ∈ Icc 0 L) (p : Slice a L 1 0 ε)
    (hp : p.val.1 ≤ L / 8) : carry s p = originAt s + locate p := by
  have ht : station s p.val.1 ≤ 4 * L := by
    unfold station
    linarith only [station_bound hL hs.2, hp, hL]
  have hpt : improved a L 1 p.val.1 = p.val.1 • dir a 1 :=
    Cutoff.admissible.inner a hL (by linarith : p.val.1 ≤ 4 * L) 1
  rw [carry, move_first hL hp, inner_center a hL (Or.inr rfl) ht, add_assoc, ← hpt]
  rfl

end Shorten

/-! ## Exact geometry of the terminal ball

The following patch is the image of our actual fourth slice, in the
coordinates centered at the pole and restricted to the closed ball. -/

def terminalPatch (a : Fin 3 → ℝ) (L ε x y z : ℝ) : Prop :=
  ∃ p : Slice a L 1 L ε, ‖locate p - originAt L‖ ≤ L / 3 ∧
    (locate p - originAt L) 0 = x ∧ (locate p - originAt L) 1 = y ∧
    (locate p - originAt L) 2 = z

theorem outside (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hr : r ∈ Icc (0 : ℝ) 1) (hm : Section L s ε t ‖n‖) (ht : 3 * L ≤ t) :
    L / 3 < ‖improved a L r t + n - originAt s‖ := by
  have hL := (scale_conditions he).1
  have ht0 : 0 ≤ t := by linarith
  have h := norm_sub_le (improved a L r t + n) n
  rw [add_sub_cancel_right, (improved_bend ha hL hr).radial t ht0] at h
  have h' := norm_le_norm_sub_add (improved a L r t + n) (originAt s)
  rw [origin_norm hs.1] at h'
  have hP := station_bound hL hs.2
  obtain ⟨_, _, hB, hsmall⟩ := Section.limits he hs hm
  rcases le_or_gt t (10 * L) with ht' | ht'
  · linarith only [h, h', hP, ht, hsmall ht', hL]
  · linarith only [h, h', hP, ht', hB, hL]

def exitPatch (δ ε x y z : ℝ) : Prop :=
  let q := diagProj x y z
  cut δ ε ≤ q ∧ sqLen x y z = q ^ 2 + (rearRadius δ ε q) ^ 2

private theorem inject_point (X Y : E) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1)
    (h2 : X 2 = Y 2) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem terminal_forward (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (X : E)
    (hp : terminalPatch a L ε (X 0) (X 1) (X 2)) :
    ‖X‖ ≤ L / 3 ∧ spliceBubble (L / 10000) ε (exitPatch (L / 10000) ε) (X 0) (X 1) (X 2) := by
  obtain ⟨hL, hδ, _⟩ := scale_conditions he
  obtain ⟨p,hb,hx,hy,hz⟩ := hp
  obtain rfl := inject_point _ X hx hy hz
  refine ⟨hb, ?_⟩
  obtain ⟨⟨t,n⟩,hm,hn⟩ := p
  change Section L L ε t ‖n‖ at hm
  change ⟪n, deriv (improved a L 1) t⟫ = 0 at hn
  change ‖improved a L 1 t + n - originAt L‖ ≤ L / 3 at hb
  dsimp only [locate]
  have ht : t < 3 * L := by
    by_contra! h
    exact (outside ha he (right_mem_Icc.mpr hL.le) (right_mem_Icc.mpr zero_le_one) hm h).not_ge hb
  cases hm with
  | cap q ht' hq hR =>
    subst t
    obtain ⟨hP,hd⟩ := inner_geometry ha hL (Or.inr rfl) (by linarith : station L q < 4 * L) hn
    rw [final_projection] at hd
    rw [← point_normSq] at hP
    exact Or.inl ⟨hP.trans hR, hd.trans_le hq⟩
  | shaft q ht' hq _ hR =>
    subst t
    have ht' : station L q < 4 * L := by linarith
    obtain ⟨hP,hd⟩ := inner_geometry ha hL (Or.inr rfl) ht' hn
    rw [final_projection] at hd
    rw [← point_normSq, hR] at hP
    apply moving_splice a hL ht'.le hδ he.1.le hq hR.le
    unfold exitPatch
    dsimp only
    change diagProj ((improved a L 1 (station L q) + n) 0 - L)
      ((improved a L 1 (station L q) + n) 1 - L) ((improved a L 1 (station L q) + n) 2 - L) = q at hd
    rw [hd]
    exact ⟨hq, hP⟩
  | elbow u hu ht' _ => linarith [(elbow_bounds L he.1.le hu).2.2.1, he.2]
  | plane ht' _ _ => linarith

private theorem decompose (ha : ∀ i, a i = -1 ∨ a i = 1) (X : E) :
    let q := diagProj (X 0) (X 1) (X 2)
    let n := X - q • dir a 1
    q ≤ ‖X‖ ∧ ⟪n, dir a 1⟫ = 0 ∧ ‖X‖ ^ 2 = q ^ 2 + ‖n‖ ^ 2 := by
  dsimp only
  rw [← final_projection a X]
  have hb := abs_real_inner_le_norm X (dir a 1)
  rw [dir_unit ha, mul_one] at hb
  refine ⟨(le_abs_self _).trans hb, ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, dir_unit ha]
    ring
  · rw [norm_sub_sq_real, inner_smul_right, norm_smul, dir_unit ha, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring

/-- Exact identification, including the reverse direction which realizes
every retained point of the round sphere and of the prescribed splice. -/
theorem terminal_iff (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (X : E) :
    terminalPatch a L ε (X 0) (X 1) (X 2) ↔
    ‖X‖ ≤ L / 3 ∧ spliceBubble (L / 10000) ε (exitPatch (L / 10000) ε) (X 0) (X 1) (X 2) := by
  refine ⟨terminal_forward ha he X, ?_⟩
  rintro ⟨hX,hp⟩
  obtain ⟨hL, hδ, he'⟩ := scale_conditions he
  let q := diagProj (X 0) (X 1) (X 2)
  let n := X - q • dir a 1
  obtain ⟨hbound, hn, hn'⟩ := decompose ha X
  have ht : station L q < 3 * L := by
    unfold station
    linarith only [show q ≤ ‖X‖ from hbound, station_bound hL le_rfl, hL, hX]
  have hE : ‖X‖ ^ 2 = sqLen (X 0) (X 1) (X 2) := (point_normSq X).symm
  have hm : Section L L ε (station L q) ‖n‖ := by
    rcases hp with ⟨hcap,hq⟩ | ⟨⟨hq,hR⟩,_⟩
    · exact .cap q rfl hq (hn'.symm.trans (hE.trans hcap))
    · have hsq : ‖n‖ ^ 2 = (rearRadius (L / 10000) ε q) ^ 2 :=
        add_left_cancel (hn'.symm.trans (hE.trans hR))
      have hu : station L q ≤ elbowStation L ε 0 := by
        linarith only [ht, (elbow_bounds L he.1.le (left_mem_Icc.mpr zero_le_one)).2.2.1,
          he.2, hL]
      exact .shaft q rfl hq hu
        ((sq_eq_sq₀ (norm_nonneg _) (rear_positive hδ he.1 he' hq).le).mp hsq)
  have ht' : station L q < 4 * L := by linarith
  have hnorm : ⟪n, deriv (improved a L 1) (station L q)⟫ = 0 := by
    rw [inner_tangent a hL ht']; exact hn
  let p : Slice a L 1 L ε := ⟨(station L q, n), hm, hnorm⟩
  have hpos : locate p - originAt L = X := by
    change improved a L 1 (station L q) + (X - q • dir a 1) - originAt L = X
    rw [inner_center a hL (Or.inr rfl) ht'.le]
    abel
  exact ⟨p, hpos.symm ▸ hX, by rw [hpos], by rw [hpos], by rw [hpos]⟩

private theorem rear_clear {x y z : ℝ} (hδ : 0 < δ)
    (hε : 0 ≤ ε) (he : ε ≤ δ / 100) (hq : cut δ ε ≤ diagProj x y z)
    (hR : sqLen x y z - diagProj x y z ^ 2 ≤ 8 * ε ^ 2) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  have hh := (rear_bounds hδ hε hq).1
  let q := diagProj x y z
  have h (u : ℝ) (hu : (u - coord q) ^ 2 ≤ 8 * ε ^ 2) : 0 < u := by
    have h' := exit_clearance hδ hε (by linarith) hh hu
    unfold coord q at h'
    linarith
  rw [← diag_perpendicular_sq] at hR
  change (x - coord q) ^ 2 + (y - coord q) ^ 2 + (z - coord q) ^ 2 ≤ 8 * ε ^ 2 at hR
  have hx := sq_nonneg (x - coord q)
  have hy := sq_nonneg (y - coord q)
  have hz := sq_nonneg (z - coord q)
  exact ⟨h x (by linarith), h y (by linarith), h z (by linarith)⟩

/-- This uses the inclusive ε ≤ δ/100 convention, including its right
endpoint. A strict bound on the width is unnecessary here. -/
theorem terminal_good (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) :
    BubblePatch (L / 10000) (terminalPatch a L ε) := by
  obtain ⟨hL,hδ,he'⟩ := scale_conditions he
  intro x y z hn
  let X : E := WithLp.toLp 2 ![x,y,z]
  have hX : ‖X‖ ^ 2 = sqLen x y z := (point_normSq X).symm
  have bad (hq : cut (L / 10000) ε ≤ diagProj x y z)
      (hp : sqLen x y z - diagProj x y z ^ 2 ≤ 8 * ε ^ 2) : False := by
    obtain ⟨hx,hy,hz⟩ := rear_clear hδ he.1.le he' hq hp
    rcases hn with h | h | h <;> linarith
  change terminalPatch a L ε (X 0) (X 1) (X 2) ↔ _
  rw [terminal_iff ha he X]
  change ‖X‖ ≤ L / 3 ∧ spliceBubble _ _ _ x y z ↔ _
  constructor
  · rintro ⟨_, ⟨hB,_⟩ | ⟨⟨hq,hR⟩,_⟩⟩
    · exact hB
    · exact (bad hq (by rw [hR, add_sub_cancel_left]; exact (rear_bounds hδ he.1.le hq).2)).elim
  · intro hB
    have hsq : sqLen x y z = (L / 10000) ^ 2 := hB
    have heq := (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp (hX.trans hsq)
    refine ⟨by linarith, Or.inl ⟨hB, ?_⟩⟩
    by_contra! hq
    have hh := (rear_bounds hδ he.1.le hq.le).1
    apply bad hq.le
    nlinarith only [hsq, hh, sq_nonneg (L / 10000 - diagProj x y z)]

theorem terminal_eight (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) {F G H : Patch}
    (hF : TipPatch (L / 100) F) (hG : TipPatch (L / 100) G) (hH : TipPatch (L / 100) H) :
    (tripleLocus F G H (terminalPatch a L ε)).ncard = 8 := by
  obtain ⟨hL,hδ,_⟩ := scale_conditions he
  exact eight_triples hδ (by linarith) hF hG hH (terminal_good ha he)

/-! ## The surface crossing at the ball boundary -/

/-- A whole two-sided sleeve consists of true normal circles, with the
height parameter measured from the pole. -/
theorem straight_circle (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hq : q ∈ Icc (L / 4) (L / 2))
    (hn : ⟪n, dir a 1⟫ = 0) (hR : ‖n‖ = ε) :
    ∃ p : Slice a L 1 L ε, p.val = (station L q, n) ∧
      locate p - originAt L = q • dir a 1 + n ∧
      ‖locate p - originAt L‖ ^ 2 = q ^ 2 + ε ^ 2 := by
  obtain ⟨hL,hδ,_⟩ := scale_conditions he
  have ht : station L q < 3 * L := by
    unfold station
    linarith only [station_bound hL le_rfl, hq.2, hL]
  have hu : station L q ≤ elbowStation L ε 0 := by
    linarith only [ht, (elbow_bounds L he.1.le (left_mem_Icc.mpr zero_le_one)).2.2.1, he.2, hL]
  have hc : cylinder (L / 10000) ε ≤ q := by
    linarith only [(cut_lt_cylinder hδ he.1).2, hq.1, hL]
  have hm : Section L L ε (station L q) ‖n‖ :=
    .shaft q rfl ((cut_lt_cylinder hδ he.1).1.le.trans hc) hu
      (hR.trans (rear_cylindrical hδ he.1 hc).symm)
  have ht' : station L q < 4 * L := by linarith
  have hn' : ⟪n, deriv (improved a L 1) (station L q)⟫ = 0 := by
    rw [inner_tangent a hL ht']; exact hn
  refine ⟨⟨(station L q, n), hm, hn'⟩, rfl, ?_, ?_⟩
  · dsimp only [locate]
    rw [inner_center a hL (Or.inr rfl) ht'.le, add_assoc, add_sub_cancel_left]
  · exact (inner_geometry ha hL (Or.inr rfl) ht' hn').1.trans (by rw [hR])

/-- The entire boundary intersection is exactly one circle, strictly
before the core port. -/
theorem port_circle (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) :
    ∃ q, L / 4 < q ∧ q < L / 3 ∧ q ^ 2 + ε ^ 2 = (L / 3) ^ 2 ∧
      ∀ X : E, (‖X‖ = L / 3 ∧ terminalPatch a L ε (X 0) (X 1) (X 2)) ↔
      ∃ n : E, ⟪n, dir a 1⟫ = 0 ∧ ‖n‖ = ε ∧ X = q • dir a 1 + n := by
  obtain ⟨hL,hδ,he'⟩ := scale_conditions he
  obtain ⟨q,hlo,hhi,_,huniq⟩ := surface_port hL he.1.le (by linarith [he.2])
  have hq : 0 < q := by linarith
  have heq := (huniq q hq.le).mpr rfl
  have hq' : q < L / 3 := by
    apply (sq_lt_sq₀ hq.le (by positivity)).mp
    linarith only [heq, sq_pos_of_pos he.1]
  refine ⟨q,hlo,hq',heq,?_⟩
  intro X
  constructor
  · rintro ⟨hX,hp⟩
    have hs : sqLen (X 0) (X 1) (X 2) = (L / 3) ^ 2 :=
      (point_normSq X).trans (by rw [hX])
    rcases (terminal_forward ha he X hp).2 with ⟨hB,_⟩ | ⟨⟨hcut,hR⟩,_⟩
    · unfold Bubble at hB
      nlinarith only [hs, hB, sq_pos_of_pos hL]
    let u := diagProj (X 0) (X 1) (X 2)
    have hu : 0 < u := by
      have h := (cut_lower hδ he.1.le he').trans hcut
      exact lt_of_lt_of_le (by positivity) h
    have hu' : L / 4 < u := by
      apply (sq_lt_sq₀ (by positivity) hu.le).mp
      have hw := (rear_bounds hδ he.1.le hcut).2
      change sqLen (X 0) (X 1) (X 2) = u ^ 2 + (rearRadius _ _ u) ^ 2 at hR
      nlinarith only [hs, hR, show (rearRadius (L / 10000) ε u) ^ 2 ≤ 8 * ε ^ 2 from hw,
        (sq_le_sq₀ he.1.le (by positivity)).mpr he.2, sq_pos_of_pos hL]
    have hc : cylinder (L / 10000) ε ≤ u := by
      linarith only [hu', (cut_lt_cylinder hδ he.1).2, hL]
    have hqeq : u = q := by
      apply (huniq u hu.le).mp
      rw [← rear_cylindrical hδ he.1 hc]
      exact hR.symm.trans hs
    obtain ⟨_,hn,hn'⟩ := decompose ha X
    refine ⟨X - u • dir a 1, hn, ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) he.1.le).mp
      apply add_left_cancel (a := u ^ 2)
      exact hn'.symm.trans (by rw [hX, hqeq, heq])
    · rw [hqeq]; abel
  · rintro ⟨n,hn,hR,hX⟩
    obtain ⟨p,_,hp,hd⟩ := straight_circle ha he ⟨hlo.le,by linarith⟩ hn hR
    have hx : ‖X‖ = L / 3 := by
      rw [hX, ← hp]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hd.trans heq)
    have hy := hp.trans hX.symm
    exact ⟨hx, p, by rw [hy, hx], by rw [hy], by rw [hy], by rw [hy]⟩

theorem circle_nonempty (a : Fin 3 → ℝ) (hε : 0 ≤ ε) :
    ∃ n : E, ⟪n, dir a 1⟫ = 0 ∧ ‖n‖ = ε := by
  let v : E := WithLp.toLp 2 ![(1 : ℝ), -1, 0]
  have hv : ‖v‖ = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← point_normSq, Real.sq_sqrt (by norm_num)]
    change (1 : ℝ) ^ 2 + (-1) ^ 2 + 0 ^ 2 = 2
    norm_num
  have hd : ⟪v, dir a 1⟫ = 0 := by
    rw [final_projection]
    change ((1 : ℝ) + (-1) + 0) / Real.sqrt 3 = 0
    norm_num
  refine ⟨(ε / Real.sqrt 2) • v, ?_, ?_⟩
  · rw [real_inner_smul_left, hd, mul_zero]
  · rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (by positivity)]

theorem port_derivative (ha : ∀ i, a i = -1 ∨ a i = 1) (hn : ⟪n, dir a 1⟫ = 0)
    (hq : 0 < q) : 0 < deriv (fun u : ℝ => ‖u • dir a 1 + n‖ ^ 2) q := by
  have hf : (fun u : ℝ => ‖u • dir a 1 + n‖ ^ 2) = fun u => u ^ 2 + ‖n‖ ^ 2 := by
    funext u
    rw [norm_add_sq_real, norm_smul, dir_unit ha, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm, inner_smul_right, hn]
    ring
  rw [hf]
  have hd : HasDerivAt (fun u : ℝ => u ^ 2 + ‖n‖ ^ 2) (2 * q) q := by
    simpa using! (((hasDerivAt_id' q).pow 2).add_const (‖n‖ ^ 2))
  rw [hd.deriv]
  positivity

/-! ## Clearance of the full exterior surface -/

theorem outer_off_doubles (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (hs : s ∈ Icc 0 L)
    (hr : r ∈ Icc (0 : ℝ) 1) (hm : Section L s ε t ‖n‖) (ht : 3 * L ≤ t) :
    OffDoubles L (signs a) (point (improved a L r t + n)) := by
  have hL := (scale_conditions he).1
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨_, _, hn, _⟩ := Section.limits he hs hm
  have hwidth : ‖n‖ < t / Real.sqrt 3 := by
    rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    linarith only [ht, mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg 3),
      mul_lt_mul_of_pos_left sqrt_three_bounds.2 hL, hL]
  rcases le_or_gt t (6 * L) with h | h
  · have hbelow : Below L (signs a) (point (improved a L r t + n)) := by
      apply below_of_norm hL (signs_ok ha)
      rw [point_normSq]
      have h' := norm_add_le (improved a L r t) n
      rw [(improved_bend ha hL hr).radial t ht0] at h'
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (by linarith)
    obtain ⟨i,hi⟩ := Cutoff.admissible.tube_avoids_axes ha L r ht0 hwidth
    refine Or.inr ⟨hbelow, ?_⟩
    fin_cases i
    · exact Or.inr (Or.inl ⟨hi 1 (by decide), hi 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hi 2 (by decide), hi 0 (by decide)⟩)
    · exact Or.inl ⟨hi 0 (by decide), hi 1 (by decide)⟩
  · have hcoord (i : Fin 3) : (improved a L r t + n) i ≠ 0 := by
      have ha' : |a i| = 1 := by rcases ha i with h' | h' <;> simp [h']
      have hmag : |improved a L r t i| = t / Real.sqrt 3 := by
        rw [improved, Cutoff.admissible.outer ha hL h.le r i, abs_mul, abs_mul, ha',
          mul_one, abs_of_nonneg ht0, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹),
          div_eq_mul_inv]
      intro hz
      have hx : improved a L r t i = -n i := eq_neg_of_add_eq_zero_left hz
      rw [hx, abs_neg, ← Real.norm_eq_abs] at hmag
      exact ((PiLp.norm_apply_le n i).trans_lt hwidth).ne hmag
    exact Or.inl ⟨hcoord 0, hcoord 1, hcoord 2⟩

theorem terminal_off_doubles (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (p : Slice a L 1 L ε)
    (hp : L / 3 ≤ ‖locate p - originAt L‖) :
    OffDoubles L (signs a) (point (locate p)) := by
  obtain ⟨hL,hδ,he'⟩ := scale_conditions he
  obtain ⟨⟨t,n⟩,hm,hn⟩ := p
  change Section L L ε t ‖n‖ at hm
  change ⟪n, deriv (improved a L 1) t⟫ = 0 at hn
  change L / 3 ≤ ‖improved a L 1 t + n - originAt L‖ at hp
  dsimp only [locate]
  rcases le_or_gt (3 * L) t with ht | ht
  · exact outer_off_doubles ha he (right_mem_Icc.mpr hL.le)
      (right_mem_Icc.mpr zero_le_one) hm ht
  cases hm with
  | cap q ht' _ hR =>
    subst t
    have hm := (inner_geometry ha hL (Or.inr rfl) (by linarith : station L q < 4 * L) hn).1
    have heq := (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp (hm.trans hR)
    linarith only [hp, heq, hL]
  | shaft q ht' hq _ hR =>
    subst t
    have hi (i : Fin 3) : (improved a L 1 (station L q) + n) i ≠ 0 := by
      have hh := moving_clearance a hL (by linarith : station L q ≤ 4 * L) hδ he.1.le he' hq hR.le i
      exact ne_of_gt (lt_trans (by positivity) hh)
    exact Or.inl ⟨hi 0, hi 1, hi 2⟩
  | elbow u hu ht' _ => linarith [(elbow_bounds L he.1.le hu).2.2.1, he.2]
  | plane ht' _ _ => linarith

private theorem collar_distance (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    (ht : t < start L none) (hu : start L none - L / 12 ≤ t)
    (hn : ‖n‖ ≤ L / 10000) :
    distSq (point (improved a L 1 (start L none))) (point (improved a L 1 t + n)) ≤
      (L / 5) ^ 2 := by
  have hs := (start_before_bend hL).2
  have hdir (u : ℝ) (hub : u ≤ 4 * L) : improved a L 1 u = u • dir a 1 :=
    Cutoff.admissible.inner a hL hub 1
  rw [point_distSq, hdir _ (by linarith), hdir t (by linarith), ← sub_sub, ← sub_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
  have h := norm_sub_le ((start L none - t) • dir a 1) n
  rw [norm_smul, dir_unit ha, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)] at h
  linarith only [h, hn, hL, hu]

/-- The surface can be outside the ball a little before the centerline
reaches its core port. Include these points in the sleeve of the port. -/
theorem terminal_sleeve (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (p : Slice a L 1 L ε)
    (hp : L / 3 ≤ ‖locate p - originAt L‖) (ht : p.val.1 ≤ 10 * L) :
    ∃ u, (none, u) ∈ domain L ∧
      distSq (point (improved a L 1 u)) (point (locate p)) ≤ (L / 5) ^ 2 := by
  obtain ⟨hL,hδ,he'⟩ := scale_conditions he
  have hn := (slice_allowed he (right_mem_Icc.mpr hL.le) p).thin ht
  rcases le_or_gt (start L none) p.val.1 with h | h
  · refine ⟨p.val.1, ⟨h, (by linarith : p.val.1 ≤ 20 * L)⟩, ?_⟩
    rw [locate, point_offset]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (by linarith)
  refine ⟨start L none, ⟨le_rfl,(port_before_foot hL none).le⟩, collar_distance ha hL h ?_ hn⟩
  have hs := (start_before_bend hL).2
  have hm := p.property.1
  cases hm with
  | cap q ht' _ hR =>
    have hq := abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖p.val.2‖] :
      q ^ 2 ≤ (L / 10000) ^ 2) hδ.le
    have hu : station L q ≤ 4 * L := by linarith
    rw [locate, ht', inner_center a hL (Or.inr rfl) hu, add_assoc, add_sub_cancel_left] at hp
    have hb := norm_add_le (q • dir a 1) p.val.2
    rw [norm_smul, dir_unit ha, mul_one, Real.norm_eq_abs] at hb
    linarith only [hp, hb, hq, hn, hL]
  | shaft q ht' hq _ _ =>
    have hu : station L q ≤ 4 * L := by linarith
    have hq0 : 0 ≤ q := by linarith [cut_lower hδ he.1.le he']
    rw [locate, ht', inner_center a hL (Or.inr rfl) hu, add_assoc, add_sub_cancel_left] at hp
    have hb := norm_add_le (q • dir a 1) p.val.2
    rw [norm_smul, dir_unit ha, mul_one, Real.norm_eq_abs, abs_of_nonneg hq0] at hb
    rw [ht', station, start]
    linarith only [hp, hb, hn, hL]
  | elbow u hu ht' _ => linarith [(elbow_bounds L he.1.le hu).2.2.1, he.2]
  | plane ht' _ _ => linarith

/-- Even the entire radius-L flat annulus of the fourth disk stays clear
of all three exterior sleeves. -/
theorem terminal_arms_clear (ha : ∀ i, a i = -1 ∨ a i = 1)
    (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) (p : Slice a L 1 L ε)
    (hp : L / 3 ≤ ‖locate p - originAt L‖)
    (i : Fin 3) (ht : t ∈ Icc (L / 3) L) :
    (L / 5) ^ 2 < distSq (arm L t i) (point (locate p)) := by
  have hL := (scale_conditions he).1
  have hr := radial ha hL
  by_contra! h
  rcases le_or_gt p.val.1 (10 * L) with hu | hu
  · obtain ⟨u,hdom,hclose⟩ := terminal_sleeve ha he p hp hu
    exact hr.sleeves_disjoint hL (v := (some i,t)) ht hdom
      (by simp : (some i : Option (Fin 3)) ≠ none) (point (locate p)) ⟨h,hclose⟩
  · have hm := Section.limits he (right_mem_Icc.mpr hL.le) p.property.1
    have hg := hr.bend_clear hL (by linarith : 4 * L ≤ p.val.1) hm.2.1
      (arm_norm i (by linarith [ht.1]) ht.2)
    have hd := dist_bound (arm L t i) (point (improved a L 1 p.val.1)) (point (locate p))
    have hR : distSq (point (improved a L 1 p.val.1)) (point (locate p)) ≤ L ^ 2 := by
      rw [locate, point_offset]
      exact (sq_le_sq₀ (norm_nonneg _) hL.le).mpr hm.2.2.1
    rw [Function.comp_apply] at hg
    nlinarith only [hg, hd, hR, h, sq_pos_of_pos hL]

/-! ## A sharp distinction between the two stages

The following counterexample concerns the tempting extension of the
post-bend enclosure to every rotation time. It explains why zero avoidance
for the stationary planes is a separate statement. -/

private theorem not_in_regions (he : ε ∈ Ioc (0 : ℝ) (L / 1000000))
    (hX : L / 10000 < ‖X‖) (hX' : ‖X‖ ≤ L + ε) (hx : X 0 ≤ 0) :
    ¬ Fourth L 0 (L / 10000) ε (X 0) (X 1) (X 2) := by
  obtain ⟨hL,hδ,hsmall⟩ := scale_conditions he
  have hb (i : Fin 3) : |X i| ≤ L + ε := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le X i).trans hX'
  have hd (i : Fin 3) (u : ℝ) (hu : |X i - u| ≤ 3 * ε) : u ^ 2 ≤ (3 * L / 2) ^ 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb i)
    obtain ⟨h₃,h₄⟩ := abs_le.mp hu
    exact sq_le_sq' (by linarith [he.2]) (by linarith [he.2])
  have hm (i : Fin 3) (u : ℝ) (hu : |u| ≤ 1) : u * X i ≤ L + ε := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hb i)
  intro h
  cases h with
  | sphere hs =>
    simp only [sub_zero] at hs
    have hsq := (sq_lt_sq₀ hδ.le (norm_nonneg _)).mpr hX
    rw [← point_normSq] at hsq
    exact hsq.ne' hs
  | exit q e hq ho hcoord =>
    linarith [exit_clearance hδ he.1.le (by linarith) hq ho]
  | outer a b c hnorm ha hb hc =>
    nlinarith only [hnorm, hd 0 a ha, hd 1 b hb, hd 2 c hc, sq_pos_of_pos hL]
  | base a b c ha hb hc hh =>
    linarith only [hm 0 a ha, hm 1 b hb, hm 2 c hc, hh, he.2, hL]

/-- At time zero with all three signs negative, an actual normal circle
at station L misses the origin yet is outside all four post-bend regions. -/
theorem premature_enclosure_false (he : ε ∈ Ioc (0 : ℝ) (L / 1000000)) :
    ∃ p : Slice (fun _ => -1) L 0 0 ε, locate p ≠ 0 ∧
      ¬ Fourth L 0 (L / 10000) ε (locate p 0) (locate p 1) (locate p 2) := by
  let a : Fin 3 → ℝ := fun _ => -1
  have ha : ∀ i, a i = -1 ∨ a i = 1 := fun _ => Or.inl rfl
  obtain ⟨hL,hδ,_⟩ := scale_conditions he
  obtain ⟨n,hn,hR⟩ := circle_nonempty a he.1.le
  have hdir : dir a 0 = -dir a 1 := by
    rw [dir_initial ha]
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, dir_end]
    simp [a]
  have hnorm : ⟪n, deriv (improved a L 0) L⟫ = 0 := by
    rw [inner_tangent a hL (by linarith), hdir, inner_neg_right, hn, neg_zero]
  have hc := cut_lt_cylinder hδ he.1
  have hm : Section L 0 ε L ‖n‖ := by
    refine .shaft L (by simp [station]) (by linarith [hc.1, hc.2]) ?_ ?_
    · linarith only [(elbow_bounds L he.1.le (left_mem_Icc.mpr zero_le_one)).2.2.1, he.2, hL]
    · rw [hR, rear_cylindrical hδ he.1 (by linarith [hc.2])]
  let p : Slice a L 0 0 ε := ⟨(L,n),hm,hnorm⟩
  refine ⟨p, bending_avoids_zero ha he (left_mem_Icc.mpr zero_le_one) p, ?_⟩
  have hlen := (improved_bend ha hL (left_mem_Icc.mpr zero_le_one)).radial L hL.le
  apply not_in_regions he
  · have h := norm_sub_le (improved a L 0 L + n) n
    rw [add_sub_cancel_right, hlen, hR] at h
    change L / 10000 < ‖improved a L 0 L + n‖
    linarith only [h, he.2, hL]
  · exact (norm_add_le (improved a L 0 L) n).trans (by rw [hlen, hR])
  · have h0 : n 0 ≤ ε := by
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs, ← hR]
      exact PiLp.norm_apply_le n 0
    have hh : ε < L / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
      linarith only [mul_lt_mul_of_pos_left sqrt_three_bounds.2 he.1, he.2, hL]
    change (Step.center Cutoff.S a L 0 L + n) 0 ≤ 0
    rw [PiLp.add_apply, Cutoff.admissible.initial ha, show a 0 = -1 from rfl,
      mul_neg_one, mul_neg, ← div_eq_mul_inv]
    linarith only [h0,hh]

/-! ## Uniform transverse crossings on the final stem

The axis crossing estimate in Bend.lean is strict. Compactness promotes this
to a single positive width for the entire chart over the exterior interval.
A transverse derivative in the axial parameter is tangent to every
constant-radius cylinder. The bound may depend on the chart and signs. -/

section Crossing

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem open_crossing {G : P × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    IsOpen {z : P × ℝ | G z ≠ 0 ∨ deriv (fun q : ℝ => G (z.1, q)) z.2 < 0} := by
  let D (z : P × ℝ) := fderiv ℝ G z (0, 1)
  have hd : Continuous D :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have he (z : P × ℝ) : deriv (fun q : ℝ => G (z.1, q)) z.2 = D z := by
    have ht := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
    exact ((hG.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 ht).deriv
  simp only [he]
  exact (isOpen_ne_fun hG.continuous continuous_const).union (isOpen_lt hd continuous_const)

/-- Take F to be any smooth chart on the normal bundle with the specified
core. For example, F(v,t) = γ(t) + A(t)v with A a moving orthonormal frame.
No transversality of the offset sections is assumed. -/
theorem tube_transverse (ha : ∀ i, a i = -1 ∨ a i = 1) (hL : 0 < L)
    {F : P × ℝ → E} (hF : ContDiff ℝ ∞ F) (hcore : ∀ q : ℝ, F (0, q) = improved a L 1 q) :
    ∃ e ∈ Ioc (0 : ℝ) (L / 1000000), ∀ v : P, ‖v‖ ≤ e →
    ∀ t ∈ Icc (L / 4) (20 * L), ∀ i : Fin 3,
    F (v, t) i = 0 → deriv (fun q : ℝ => F (v, q) i) t < 0 := by
  let U (i : Fin 3) := {z : P × ℝ |
    F z i ≠ 0 ∨ deriv (fun q : ℝ => F (z.1, q) i) z.2 < 0}
  have ho : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite fun i =>
    open_crossing (contDiff_euclidean.mp hF i)
  have h0 : ({0} : Set P) ×ˢ Icc (L / 4) (20 * L) ⊆ ⋂ i, U i := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    change v = 0 at hv
    change t ∈ Icc (L / 4) (20 * L) at ht
    subst v
    refine mem_iInter.mpr fun i => ?_
    change F (0,t) i ≠ 0 ∨ deriv (fun q : ℝ => F (0,q) i) t < 0
    simp only [hcore]
    exact or_iff_not_imp_left.mpr fun h => improved_transverse ha hL
      (by linarith [ht.1]) i (not_not.mp h)
  obtain ⟨V, W, hV, _, hv, hw, hvw⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc ho h0
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hV 0 (hv (mem_singleton _))
  refine ⟨min (d / 2) (L / 1000000), ⟨by positivity, min_le_right _ _⟩, ?_⟩
  intro v hv' t ht i hhit
  have hvin : v ∈ V := hsub (by
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hd, hv'.trans (min_le_left _ _)])
  have hu : (v,t) ∈ U i := mem_iInter.mp (hvw (show (v,t) ∈ V ×ˢ W from ⟨hvin,hw ht⟩)) i
  exact hu.resolve_left (not_not.mpr hhit)

end Crossing

end MarkedBendBridge
end

#print axioms MarkedBendBridge.axis_eq
#print axioms MarkedBendBridge.exterior_axes
#print axioms MarkedBendBridge.enlarged_embedding
#print axioms MarkedBendBridge.tube_outer
#print axioms MarkedBendBridge.rear_smooth
#print axioms MarkedBendBridge.moving_clearance
#print axioms MarkedBendBridge.elbow_smooth
#print axioms MarkedBendBridge.elbow_simple
#print axioms MarkedBendBridge.bending_avoids_zero
#print axioms MarkedBendBridge.section_fourth
#print axioms MarkedBendBridge.no_common_point
#print axioms MarkedBendBridge.Shorten.move_smooth
#print axioms MarkedBendBridge.Shorten.move_lower
#print axioms MarkedBendBridge.Shorten.shift_bijective
#print axioms MarkedBendBridge.Shorten.carry_injective
#print axioms MarkedBendBridge.Shorten.carry_fourth
#print axioms MarkedBendBridge.terminal_iff
#print axioms MarkedBendBridge.terminal_eight
#print axioms MarkedBendBridge.port_circle
#print axioms MarkedBendBridge.port_derivative
#print axioms MarkedBendBridge.terminal_off_doubles
#print axioms MarkedBendBridge.terminal_arms_clear
#print axioms MarkedBendBridge.premature_enclosure_false
#print axioms MarkedBendBridge.tube_transverse
