import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The terminal configuration in the direct extraction

All coordinates in the sphere and collar calculations are relative to the
marked pole P. In `Tip ρ x y z`, x denotes the axial coordinate of the first
tip. Cyclic relabelling gives the other two tips. Thus the statements about a
bubble and two tips apply to each pair in its positively oriented cyclic order.
The matrix rows are radius vectors with arbitrary nonzero normal multipliers.

The exterior calculations later in the file use the original chart origin O,
with P = (L,L,L). All distances are squared Euclidean distances.
-/

namespace MarkedTips

def sqLen (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2

def Tip (ρ x y z : ℝ) : Prop := sqLen (x + ρ) y z = ρ ^ 2

def Bubble (δ x y z : ℝ) : Prop := sqLen x y z = δ ^ 2

def ThreeTips (ρ x y z : ℝ) : Prop :=
  Tip ρ x y z ∧ Tip ρ y z x ∧ Tip ρ z x y

def TwoTipsBubble (ρ δ x y z : ℝ) : Prop :=
  Tip ρ x y z ∧ Tip ρ y z x ∧ Bubble δ x y z

variable {ρ δ x y z : ℝ}

theorem tip_power : Tip ρ x y z ↔ sqLen x y z + 2 * ρ * x = 0 := by
  unfold Tip sqLen
  constructor <;> intro h <;> linarith

theorem tip_coordinates (hρ : 0 < ρ) (ht : Tip ρ x y z) :
    -2 * ρ ≤ x ∧ x ≤ 0 ∧ |y| ≤ ρ ∧ |z| ≤ ρ := by
  unfold Tip sqLen at ht
  have hx : |x + ρ| ≤ ρ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y, sq_nonneg z]) hρ.le
  rw [abs_le] at hx
  exact ⟨by linarith, by linarith,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x + ρ), sq_nonneg z]) hρ.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x + ρ), sq_nonneg y]) hρ.le⟩

theorem tip_in_double_radius (hρ : 0 < ρ) (ht : Tip ρ x y z) :
    sqLen x y z ≤ (2 * ρ) ^ 2 := by
  nlinarith only [tip_power.mp ht, mul_le_mul_of_nonneg_left (tip_coordinates hρ ht).1 hρ.le]

/-- The only intersections are P and P - (2ρ/3)(1,1,1). -/
theorem three_tips_iff (hρ : 0 < ρ) :
    ThreeTips ρ x y z ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = -2 * ρ / 3 ∧ y = -2 * ρ / 3 ∧ z = -2 * ρ / 3) := by
  constructor
  · rintro ⟨hx, hy, hz⟩
    rw [tip_power] at hx hy hz
    unfold sqLen at hx hy hz
    have hyx : y = x := mul_left_cancel₀ hρ.ne' (by linarith)
    have hzx : z = x := mul_left_cancel₀ hρ.ne' (by linarith)
    subst y
    subst z
    have hf : x * (3 * x + 2 * ρ) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h | h
    · exact Or.inl ⟨h, h, h⟩
    · have hx' : x = -2 * ρ / 3 := by linarith
      exact Or.inr ⟨hx', hx', hx'⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      unfold ThreeTips Tip sqLen <;> constructor <;> try constructor
    all_goals ring

/-- The exact threshold also detects a quadruple if one were to shrink ρ
with δ fixed. -/
theorem quadruple_iff (hρ : 0 < ρ) (hδ : 0 < δ) :
    ThreeTips ρ x y z ∧ Bubble δ x y z ↔
      3 * δ ^ 2 = 4 * ρ ^ 2 ∧
      x = -2 * ρ / 3 ∧ y = -2 * ρ / 3 ∧ z = -2 * ρ / 3 := by
  rw [three_tips_iff hρ]
  unfold Bubble sqLen
  constructor
  · rintro ⟨h, hb⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · nlinarith [sq_pos_of_pos hδ]
    · exact ⟨by linarith, rfl, rfl, rfl⟩
  · rintro ⟨hs, rfl, rfl, rfl⟩
    exact ⟨Or.inr ⟨rfl, rfl, rfl⟩, by linarith⟩

theorem no_quadruple (hδ : 0 < δ) (hsmall : δ < ρ / 10) :
    ¬ (ThreeTips ρ x y z ∧ Bubble δ x y z) := by
  have hρ : 0 < ρ := by linarith
  intro h
  have he := ((quadruple_iff hρ hδ).mp h).1
  nlinarith only [he, sq_pos_of_pos hδ, (sq_lt_sq₀ hδ.le (by linarith)).mpr hsmall]

/-! ## Bubble triples -/

noncomputable def pairCoord (ρ δ : ℝ) : ℝ := -(δ ^ 2) / (2 * ρ)

noncomputable def freeSq (ρ δ : ℝ) : ℝ := δ ^ 2 - 2 * pairCoord ρ δ ^ 2

theorem free_sq_formula (hρ : 0 < ρ) :
    freeSq ρ δ = δ ^ 2 - δ ^ 4 / (2 * ρ ^ 2) := by
  unfold freeSq pairCoord
  field_simp

theorem pair_coord_bounds (hδ : 0 < δ) (hsmall : δ < ρ / 10) :
    -δ / 20 < pairCoord ρ δ ∧ pairCoord ρ δ < 0 := by
  have hden : 0 < 2 * ρ := by linarith
  unfold pairCoord
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith only [mul_lt_mul_of_pos_left hsmall hδ]
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hδ)) hden

/-- In particular the two solutions on every pair are distinct. -/
theorem free_sq_pos (hδ : 0 < δ) (hsmall : δ < ρ / 10) : 0 < freeSq ρ δ := by
  obtain ⟨hl, hu⟩ := pair_coord_bounds hδ hsmall
  have h : pairCoord ρ δ ^ 2 < (δ / 20) ^ 2 := by
    apply sq_lt_sq' <;> linarith
  unfold freeSq
  nlinarith only [h, sq_pos_of_pos hδ]

theorem two_tips_bubble_sq_iff (hρ : 0 < ρ) :
    TwoTipsBubble ρ δ x y z ↔
      x = pairCoord ρ δ ∧ y = pairCoord ρ δ ∧ z ^ 2 = freeSq ρ δ := by
  have hp : pairCoord ρ δ * (2 * ρ) = -(δ ^ 2) :=
    (eq_div_iff (by positivity : 2 * ρ ≠ 0)).mp rfl
  unfold TwoTipsBubble Bubble
  rw [tip_power, tip_power]
  unfold sqLen freeSq
  constructor
  · rintro ⟨hx, hy, hb⟩
    have hx' : x = pairCoord ρ δ := mul_left_cancel₀ hρ.ne' (by linarith)
    have hy' : y = pairCoord ρ δ := mul_left_cancel₀ hρ.ne' (by linarith)
    subst x
    subst y
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨rfl, rfl, hz⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem two_tips_bubble_iff (hδ : 0 < δ) (hsmall : δ < ρ / 10) :
    TwoTipsBubble ρ δ x y z ↔
      x = pairCoord ρ δ ∧ y = pairCoord ρ δ ∧
      (z = Real.sqrt (freeSq ρ δ) ∨ z = -Real.sqrt (freeSq ρ δ)) := by
  have hρ : 0 < ρ := by linarith
  rw [two_tips_bubble_sq_iff hρ, ← sq_eq_sq_iff_eq_or_eq_neg,
    Real.sq_sqrt (free_sq_pos hδ hsmall).le]

/-! ## Normal determinants and transversality -/

def tipNormals (ρ x y z a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a * (x + ρ), a * y, a * z;
     b * x, b * (y + ρ), b * z;
     c * x, c * y, c * (z + ρ)]

def pairBubbleNormals (ρ x y z a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a * (x + ρ), a * y, a * z;
     b * x, b * (y + ρ), b * z;
     c * x, c * y, c * z]

theorem tip_det (ρ x y z a b c : ℝ) :
    (tipNormals ρ x y z a b c).det = a * b * c * ρ ^ 2 * (ρ + x + y + z) := by
  simp [tipNormals, Matrix.det_fin_three]
  ring

theorem pair_bubble_det (ρ x y z a b c : ℝ) :
    (pairBubbleNormals ρ x y z a b c).det = a * b * c * ρ ^ 2 * z := by
  simp [pairBubbleNormals, Matrix.det_fin_three]
  ring

theorem opposite_tip_dets (ρ a b c : ℝ) :
    (tipNormals ρ 0 0 0 a b c).det = a * b * c * ρ ^ 3 ∧
    (tipNormals ρ (-2 * ρ / 3) (-2 * ρ / 3) (-2 * ρ / 3) a b c).det =
      -(a * b * c * ρ ^ 3) := by
  rw [tip_det, tip_det]
  constructor <;> ring

variable {a b c : ℝ}

theorem tips_transverse (hρ : 0 < ρ) (ht : ThreeTips ρ x y z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ (fun i => tipNormals ρ x y z a b c i) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  have h : a * b * c * ρ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero _ hρ.ne')
  rcases (three_tips_iff hρ).mp ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [(opposite_tip_dets ρ a b c).1]
    exact h
  · rw [(opposite_tip_dets ρ a b c).2]
    exact neg_ne_zero.mpr h

theorem pair_bubble_transverse (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (ht : TwoTipsBubble ρ δ x y z) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ (fun i => pairBubbleNormals ρ x y z a b c i) := by
  have hρ : 0 < ρ := by linarith
  have hz : z ^ 2 = freeSq ρ δ := ((two_tips_bubble_sq_iff hρ).mp ht).2.2
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hz
    exact (free_sq_pos hδ hsmall).ne hz
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [pair_bubble_det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
    (pow_ne_zero _ hρ.ne')) hz0

/-! ## The trimmed tips and the bubble exit

The abstract conditions only constrain the portions that can affect
intersections. In particular they place no smoothness or embeddedness
requirements on a sheet; those are separate meridian arguments. -/

abbrev Patch := ℝ → ℝ → ℝ → Prop

structure TipPatch (ρ : ℝ) (F : Patch) : Prop where
  front : ∀ {x y z}, -ρ ≤ x → (F x y z ↔ Tip ρ x y z)
  rear : ∀ {x y z}, F x y z → x < -ρ → |y| ≤ ρ ∧ |z| ≤ ρ

def BubblePatch (δ : ℝ) (B : Patch) : Prop :=
  ∀ {x y z}, (x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0) → (B x y z ↔ Bubble δ x y z)

variable {F G H B : Patch}

theorem TipPatch.bounds (hF : TipPatch ρ F) (hρ : 0 < ρ) (hf : F x y z) :
    x ≤ 0 ∧ |y| ≤ ρ ∧ |z| ≤ ρ := by
  rcases le_or_gt (-ρ) x with hx | hx
  · exact (tip_coordinates hρ ((hF.front hx).mp hf)).2
  · exact ⟨by linarith, hF.rear hf hx⟩

/-- Every pairwise tip intersection is on the unchanged round portions. -/
theorem trimmed_pair_iff (hρ : 0 < ρ) (hF : TipPatch ρ F) (hG : TipPatch ρ G) :
    F x y z ∧ G y z x ↔ Tip ρ x y z ∧ Tip ρ y z x := by
  constructor
  · rintro ⟨hf, hg⟩
    exact ⟨(hF.front (abs_le.mp (hG.bounds hρ hg).2.2).1).mp hf,
           (hG.front (abs_le.mp (hF.bounds hρ hf).2.1).1).mp hg⟩
  · rintro ⟨ht, hu⟩
    exact ⟨(hF.front (abs_le.mp (tip_coordinates hρ hu).2.2.2).1).mpr ht,
           (hG.front (abs_le.mp (tip_coordinates hρ ht).2.2.1).1).mpr hu⟩

theorem trimmed_three_iff (hρ : 0 < ρ)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hH : TipPatch ρ H) :
    F x y z ∧ G y z x ∧ H z x y ↔ ThreeTips ρ x y z := by
  constructor
  · rintro ⟨hf, hg, hh⟩
    exact ⟨((trimmed_pair_iff hρ hF hG).mp ⟨hf, hg⟩).1,
           (trimmed_pair_iff hρ hG hH).mp ⟨hg, hh⟩⟩
  · rintro ⟨ht, hu, hv⟩
    exact ⟨((trimmed_pair_iff hρ hF hG).mpr ⟨ht, hu⟩).1,
           (trimmed_pair_iff hρ hG hH).mpr ⟨hu, hv⟩⟩

theorem trimmed_two_bubble_iff (hρ : 0 < ρ)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hB : BubblePatch δ B) :
    F x y z ∧ G y z x ∧ B x y z ↔ TwoTipsBubble ρ δ x y z := by
  rw [← and_assoc, trimmed_pair_iff hρ hF hG]
  unfold TwoTipsBubble
  rw [← and_assoc]
  exact and_congr_right fun ht => hB (Or.inl (tip_coordinates hρ ht.1).2.1)

theorem no_trimmed_quadruple (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hH : TipPatch ρ H)
    (hB : BubblePatch δ B) : ¬ (F x y z ∧ G y z x ∧ H z x y ∧ B x y z) := by
  have hρ : 0 < ρ := by linarith
  rintro ⟨hf, hg, hh, hb⟩
  exact no_quadruple hδ hsmall
    ⟨(trimmed_three_iff hρ hF hG hH).mp ⟨hf, hg, hh⟩,
     (hB (Or.inl (hF.bounds hρ hf).1)).mp hb⟩

/-! ## Concrete A4 cutoffs

At the start of the blend, the signed axial distance from the *sphere
center* is `cut ρ η`. The corresponding depth from the pole is ρ + cut.
The following estimates are independent of the choice of smooth cutoff. -/

noncomputable def cut (ρ η : ℝ) : ℝ := ρ - 4 * η ^ 2 / ρ

variable {η ε q R s : ℝ}

theorem cut_large (hρ : 0 < ρ) (hη : 0 ≤ η) (hsmall : η < ρ / 100) :
    99 * ρ / 100 < cut ρ η := by
  have he := (sq_lt_sq₀ hη (by positivity)).mpr hsmall
  have h : 4 * η ^ 2 / ρ < ρ / 100 := by
    rw [div_lt_iff₀ hρ]
    nlinarith only [he, sq_pos_of_pos hρ]
  unfold cut
  linarith

theorem cut_open (hρ : 0 < ρ) (hη : 0 ≤ η) (hsmall : η < ρ / 100) :
    0 < cut ρ η := by
  linarith [cut_large hρ hη hsmall]

/-- Even the whole deleted cap lies in the claimed narrow cylinder. -/
theorem cut_radius_sq (hρ : 0 < ρ) (hη : 0 ≤ η) (hsmall : η < ρ / 100)
    (hq : cut ρ η ≤ q) : ρ ^ 2 - q ^ 2 ≤ 8 * η ^ 2 := by
  have hc := cut_open hρ hη hsmall
  have hh := (sq_le_sq₀ hc.le (hc.le.trans hq)).mpr hq
  have he : (4 * η ^ 2 / ρ) * ρ = 4 * η ^ 2 := div_mul_cancel₀ _ hρ.ne'
  unfold cut at hh
  nlinarith only [hh, he, sq_nonneg (4 * η ^ 2 / ρ)]

theorem blend_bounds (hρ : 0 < ρ) (hη : 0 ≤ η) (hsmall : η < ρ / 100)
    (hq : cut ρ η ≤ q) (hR : 0 ≤ R) (hr : R ^ 2 = ρ ^ 2 - q ^ 2)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ (1 - s) * R + s * η ∧ (1 - s) * R + s * η ≤ 3 * η := by
  have ht : R ≤ 3 * η := le_of_sq_le_sq
    (by nlinarith only [hr, cut_radius_sq hρ hη hsmall hq, sq_nonneg η]) (by positivity)
  have h1 : 0 ≤ 1 - s := by linarith
  constructor
  · positivity
  · nlinarith only [mul_le_mul_of_nonneg_left ht h1, mul_nonneg hs hη]

/-- Arbitrary replacement inside the rear cylinder. This includes the blend
and the round stem up to the free ball boundary. -/
def spliceTip (ρ η : ℝ) (A : Patch) (x y z : ℝ) : Prop :=
  (Tip ρ x y z ∧ -x ≤ ρ + cut ρ η) ∨
  (A x y z ∧ ρ + cut ρ η ≤ -x ∧ y ^ 2 + z ^ 2 ≤ (3 * η) ^ 2)

theorem splice_tip_good (A : Patch) (hρ : 0 < ρ) (hη : 0 ≤ η) (hsmall : η < ρ / 100) :
    TipPatch ρ (spliceTip ρ η A) := by
  have hc := cut_open hρ hη hsmall
  constructor
  · intro x y z hx
    constructor
    · rintro (⟨ht, _⟩ | ⟨_, hd, _⟩)
      · exact ht
      · linarith
    · intro ht
      exact Or.inl ⟨ht, by linarith⟩
  · intro x y z h _
    rcases h with ⟨ht, _⟩ | ⟨_, _, hr⟩
    · exact (tip_coordinates hρ ht).2.2
    · have hh : (3 * η) ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (by positivity) hρ.le).mpr (by linarith)
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z]) hρ.le,
             abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hρ.le⟩

/-- Projection on the unit positive diagonal, and the common coordinate of
the projected point. -/
noncomputable def diagProj (x y z : ℝ) : ℝ := (x + y + z) / Real.sqrt 3
noncomputable def coord (q : ℝ) : ℝ := q / Real.sqrt 3

theorem sqrt_three_bounds : 3 / 2 < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem coord_sq (q : ℝ) : 3 * coord q ^ 2 = q ^ 2 := by
  unfold coord
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem diag_sum (x y z : ℝ) : x + y + z = 3 * coord (diagProj x y z) := by
  unfold coord diagProj
  rw [div_div]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hs]
  ring

theorem diag_perpendicular_sq (x y z : ℝ) :
    sqLen (x - coord (diagProj x y z)) (y - coord (diagProj x y z))
      (z - coord (diagProj x y z)) = sqLen x y z - diagProj x y z ^ 2 := by
  unfold sqLen
  nlinarith only [congrArg (fun t => t * coord (diagProj x y z)) (diag_sum x y z),
    coord_sq (diagProj x y z)]

theorem diagonal_cylinder_clear (hδ : 0 < δ) (hε : 0 ≤ ε) (hsmall : ε < δ / 100)
    (hq : cut δ ε ≤ q)
    (hr : sqLen (x - coord q) (y - coord q) (z - coord q) ≤ (3 * ε) ^ 2) :
    δ / 2 < x ∧ δ / 2 < y ∧ δ / 2 < z := by
  have hlow : 99 * δ / 100 < q := lt_of_lt_of_le (cut_large hδ hε hsmall) hq
  have hu : 54 * δ / 100 < coord q := by
    unfold coord
    rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    nlinarith only [hlow, mul_lt_mul_of_pos_left sqrt_three_bounds.2 hδ, hδ]
  unfold sqLen at hr
  have hx := (abs_le.mp (abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (y - coord q), sq_nonneg (z - coord q)] :
      (x - coord q) ^ 2 ≤ (3 * ε) ^ 2) (by positivity))).1
  have hy := (abs_le.mp (abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (x - coord q), sq_nonneg (z - coord q)] :
      (y - coord q) ^ 2 ≤ (3 * ε) ^ 2) (by positivity))).1
  have hz := (abs_le.mp (abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (x - coord q), sq_nonneg (y - coord q)] :
      (z - coord q) ^ 2 ≤ (3 * ε) ^ 2) (by positivity))).1
  exact ⟨by linarith, by linarith, by linarith⟩

def spliceBubble (δ ε : ℝ) (A : Patch) (x y z : ℝ) : Prop :=
  (Bubble δ x y z ∧ diagProj x y z ≤ cut δ ε) ∨
  (A x y z ∧ ∃ q, cut δ ε ≤ q ∧
    sqLen (x - coord q) (y - coord q) (z - coord q) ≤ (3 * ε) ^ 2)

theorem splice_bubble_good (A : Patch) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hsmall : ε < δ / 100) :
    BubblePatch δ (spliceBubble δ ε A) := by
  intro x y z ho
  have hclear : ∀ q, cut δ ε ≤ q →
      sqLen (x - coord q) (y - coord q) (z - coord q) ≤ (3 * ε) ^ 2 → False := by
    intro q hq hr
    obtain ⟨hx, hy, hz⟩ := diagonal_cylinder_clear hδ hε hsmall hq hr
    rcases ho with h | h | h <;> linarith
  constructor
  · rintro (⟨hb, _⟩ | ⟨_, q, hq, hr⟩)
    · exact hb
    · exact (hclear q hq hr).elim
  · intro hb
    refine Or.inl ⟨hb, ?_⟩
    by_contra! hq
    apply hclear (diagProj x y z) hq.le
    rw [diag_perpendicular_sq, show sqLen x y z = δ ^ 2 from hb]
    nlinarith only [cut_radius_sq hδ hε hsmall hq.le, sq_nonneg ε]

/-! ## Terminal certificate, including double intersections -/

theorem trimmed_tip_bubble_iff (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (hF : TipPatch ρ F) (hB : BubblePatch δ B) :
    F x y z ∧ B x y z ↔ Tip ρ x y z ∧ Bubble δ x y z := by
  have hρ : 0 < ρ := by linarith
  have hx (hb : Bubble δ x y z) : -ρ ≤ x := by
    unfold Bubble sqLen at hb
    have h : |x| ≤ δ :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y, sq_nonneg z]) hδ.le
    linarith [(abs_le.mp h).1]
  constructor
  · rintro ⟨hf, hb⟩
    have ht := (hB (Or.inl (hF.bounds hρ hf).1)).mp hb
    exact ⟨(hF.front (hx ht)).mp hf, ht⟩
  · rintro ⟨ht, hb⟩
    exact ⟨(hF.front (hx hb)).mpr ht,
      (hB (Or.inl (tip_coordinates hρ ht).2.1)).mpr hb⟩

/-- At a double point of any two tips their radius vectors are orthogonal. -/
theorem tip_dot_zero (hx : Tip ρ x y z) (hy : Tip ρ y z x) :
    (x + ρ) * x + y * (y + ρ) + z * z = 0 := by
  unfold Tip sqLen at hx hy
  linarith

/-- The Gram determinant at a tip-bubble double point is strictly positive. -/
theorem tip_bubble_gram (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (hx : Tip ρ x y z) (hb : Bubble δ x y z) :
    0 < ρ ^ 2 * δ ^ 2 - ((x + ρ) * x + y * y + z * z) ^ 2 := by
  have hρ : 0 < ρ := by linarith
  have h : (x + ρ) * x + y * y + z * z = δ ^ 2 / 2 := by
    unfold Tip sqLen at hx
    unfold Bubble sqLen at hb
    linarith
  rw [h]
  have hh : (δ / 2) ^ 2 < ρ ^ 2 := (sq_lt_sq₀ (by positivity) hρ.le).mpr (by linarith)
  nlinarith only [mul_lt_mul_of_pos_right hh (sq_pos_of_pos hδ)]

/-- The exact triple loci survive the four splices. The three ordinary
stem widths may be chosen independently. Apply with cyclically relabelled
coordinates and patches to get each of the three tip pairs. -/
theorem terminal_loci (F G H B : Patch) {η₁ η₂ η₃ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (h₁ : 0 ≤ η₁ ∧ η₁ < ρ / 100) (h₂ : 0 ≤ η₂ ∧ η₂ < ρ / 100)
    (h₃ : 0 ≤ η₃ ∧ η₃ < ρ / 100) (he : 0 ≤ ε ∧ ε < δ / 100) (x y z : ℝ) :
    let A₁ := spliceTip ρ η₁ F x y z
    let A₂ := spliceTip ρ η₂ G y z x
    let A₃ := spliceTip ρ η₃ H z x y
    let A₄ := spliceBubble δ ε B x y z
    (A₁ ∧ A₂ ∧ A₃ ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (x = -2 * ρ / 3 ∧ y = -2 * ρ / 3 ∧ z = -2 * ρ / 3)) ∧
    (A₁ ∧ A₂ ∧ A₄ ↔
      x = pairCoord ρ δ ∧ y = pairCoord ρ δ ∧
      (z = Real.sqrt (freeSq ρ δ) ∨ z = -Real.sqrt (freeSq ρ δ))) ∧
    ¬ (A₁ ∧ A₂ ∧ A₃ ∧ A₄) := by
  have hρ : 0 < ρ := by linarith
  have hF := splice_tip_good F hρ h₁.1 h₁.2
  have hG := splice_tip_good G hρ h₂.1 h₂.2
  have hH := splice_tip_good H hρ h₃.1 h₃.2
  have hB : BubblePatch δ (spliceBubble δ ε B) := splice_bubble_good B hδ he.1 he.2
  exact ⟨(trimmed_three_iff hρ hF hG hH).trans (three_tips_iff hρ),
    (trimmed_two_bubble_iff hρ hF hG hB).trans (two_tips_bubble_iff hδ hsmall),
    no_trimmed_quadruple hδ hsmall hF hG hH hB⟩

/-- Two three-tip binary sign assignments with equal negative counts
allow both an even matching and an odd matching. Thus a proper frame
matching always exists, including when the two input frames have opposite
handedness. This is an unordered comparison after releasing the labels. -/
theorem both_matching_parities :
    ∀ a b c x y z : Bool,
    a.toNat + b.toNat + c.toNat = x.toNat + y.toNat + z.toNat →
    ((a = x ∧ b = y ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y)) ∧
    ((a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨ (a = z ∧ b = y ∧ c = x)) := by
  decide

/-! ## Counting the surviving triple points -/

abbrev XYZ := ℝ × ℝ × ℝ

def triples123 (F G H : Patch) : Set XYZ :=
  {p | F p.1 p.2.1 p.2.2 ∧ G p.2.1 p.2.2 p.1 ∧ H p.2.2 p.1 p.2.1}

def triples124 (F G B : Patch) : Set XYZ :=
  {p | F p.1 p.2.1 p.2.2 ∧ G p.2.1 p.2.2 p.1 ∧ B p.1 p.2.1 p.2.2}

def triples234 (G H B : Patch) : Set XYZ :=
  {p | G p.2.1 p.2.2 p.1 ∧ H p.2.2 p.1 p.2.1 ∧ B p.1 p.2.1 p.2.2}

def triples314 (H F B : Patch) : Set XYZ :=
  {p | H p.2.2 p.1 p.2.1 ∧ F p.1 p.2.1 p.2.2 ∧ B p.1 p.2.1 p.2.2}

def tripleLocus (F G H B : Patch) : Set XYZ :=
  (triples123 F G H ∪ triples124 F G B) ∪ (triples234 G H B ∪ triples314 H F B)

theorem count_tips (hρ : 0 < ρ)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hH : TipPatch ρ H) :
    (triples123 F G H).ncard = 2 := by
  apply Set.ncard_eq_two.mpr
  refine ⟨(0, 0, 0), (-2 * ρ / 3, -2 * ρ / 3, -2 * ρ / 3), ?_, ?_⟩
  · intro he
    have hx : (0 : ℝ) = -2 * ρ / 3 := congrArg Prod.fst he
    linarith
  · apply Set.ext
    rintro ⟨x, y, z⟩
    simp only [triples123, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    exact (trimmed_three_iff hρ hF hG hH).trans (three_tips_iff hρ)

theorem count_bubble_pair (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hB : BubblePatch δ B) :
    (triples124 F G B).ncard = 2 := by
  have hρ : 0 < ρ := by linarith
  apply Set.ncard_eq_two.mpr
  refine ⟨(pairCoord ρ δ, pairCoord ρ δ, Real.sqrt (freeSq ρ δ)),
    (pairCoord ρ δ, pairCoord ρ δ, -Real.sqrt (freeSq ρ δ)), ?_, ?_⟩
  · intro he
    have hz : Real.sqrt (freeSq ρ δ) = -Real.sqrt (freeSq ρ δ) :=
      congrArg (fun p : XYZ => p.2.2) he
    linarith [Real.sqrt_pos_of_pos (free_sq_pos hδ hsmall)]
  · apply Set.ext
    rintro ⟨x, y, z⟩
    simp only [triples124, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    rw [trimmed_two_bubble_iff hρ hF hG hB, two_tips_bubble_iff hδ hsmall,
      and_or_left, and_or_left]

def rotate (B : Patch) : Patch := fun x y z => B z x y

theorem BubblePatch.rotate_good (hB : BubblePatch δ B) : BubblePatch δ (rotate B) := by
  intro x y z h
  have ho : z ≤ 0 ∨ x ≤ 0 ∨ y ≤ 0 := by
    rcases h with hx | hy | hz
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl hz
  have he : sqLen z x y = sqLen x y z := by unfold sqLen; ring
  rw [rotate, hB ho, Bubble, Bubble, he]

/-- For the four labelled patches, all eight transverse triples occur at
distinct spatial points. The two normal independence lemmas above address
the corresponding round germs. -/
theorem eight_triples (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (hF : TipPatch ρ F) (hG : TipPatch ρ G) (hH : TipPatch ρ H)
    (hB : BubblePatch δ B) : (tripleLocus F G H B).ncard = 8 := by
  have hρ : 0 < ρ := by linarith
  have h1 := count_tips hρ hF hG hH
  have h2 := count_bubble_pair hδ hsmall hF hG hB
  have h3 : (triples234 G H B).ncard = 2 := by
    rw [← count_bubble_pair hδ hsmall hG hH (BubblePatch.rotate_good hB)]
    exact Set.ncard_congr (fun p _ => (p.2.1, p.2.2, p.1))
      (fun _ hp => hp) (fun p r _ _ he => congrArg (fun t : XYZ => (t.2.2, t.1, t.2.1)) he)
      (fun r hr => ⟨(r.2.2, r.1, r.2.1), hr, rfl⟩)
  have h4 : (triples314 H F B).ncard = 2 := by
    rw [← count_bubble_pair hδ hsmall hH hF (BubblePatch.rotate_good (BubblePatch.rotate_good hB))]
    exact Set.ncard_congr (fun p _ => (p.2.2, p.1, p.2.1))
      (fun _ hp => hp) (fun p r _ _ he => congrArg (fun t : XYZ => (t.2.1, t.2.2, t.1)) he)
      (fun r hr => ⟨(r.2.1, r.2.2, r.1), hr, rfl⟩)
  have hq := fun (p : XYZ) => no_trimmed_quadruple (x := p.1) (y := p.2.1) (z := p.2.2)
    hδ hsmall hF hG hH hB
  have h12 : Disjoint (triples123 F G H) (triples124 F G B) :=
    Set.disjoint_left.mpr fun p ha hb => hq p ⟨ha.1, ha.2.1, ha.2.2, hb.2.2⟩
  have h34 : Disjoint (triples234 G H B) (triples314 H F B) :=
    Set.disjoint_left.mpr fun p ha hb => hq p ⟨hb.2.1, ha.1, ha.2.1, ha.2.2⟩
  have hd : Disjoint (triples123 F G H ∪ triples124 F G B) (triples234 G H B ∪ triples314 H F B) := by
    apply Set.disjoint_left.mpr
    rintro p (ha | ha) (hb | hb)
    · exact hq p ⟨ha.1, ha.2.1, ha.2.2, hb.2.2⟩
    · exact hq p ⟨ha.1, ha.2.1, ha.2.2, hb.2.2⟩
    · exact hq p ⟨ha.1, ha.2.1, hb.2.1, ha.2.2⟩
    · exact hq p ⟨ha.1, ha.2.1, hb.1, ha.2.2⟩
  have hf {T : Set XYZ} (hc : T.ncard = 2) : T.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hc]; decide)
  rw [tripleLocus, Set.ncard_union_eq hd ((hf h1).union (hf h2)) ((hf h3).union (hf h4)),
    Set.ncard_union_eq h12 (hf h1) (hf h2), Set.ncard_union_eq h34 (hf h3) (hf h4),
    h1, h2, h3, h4]

theorem eight_after_splicing (F G H B : Patch) {η₁ η₂ η₃ : ℝ}
    (hδ : 0 < δ) (hsmall : δ < ρ / 10)
    (h₁ : 0 ≤ η₁ ∧ η₁ < ρ / 100) (h₂ : 0 ≤ η₂ ∧ η₂ < ρ / 100)
    (h₃ : 0 ≤ η₃ ∧ η₃ < ρ / 100) (he : 0 ≤ ε ∧ ε < δ / 100) :
    (tripleLocus (spliceTip ρ η₁ F) (spliceTip ρ η₂ G) (spliceTip ρ η₃ H)
      (spliceBubble δ ε B)).ncard = 8 := by
  have hρ : 0 < ρ := by linarith
  exact eight_triples hδ hsmall (splice_tip_good F hρ h₁.1 h₁.2)
    (splice_tip_good G hρ h₂.1 h₂.2) (splice_tip_good H hρ h₃.1 h₃.2)
    (splice_bubble_good B hδ he.1 he.2)

/-! ## All four exterior axes

Here coordinates are based at O. The radius parameter q of the fourth
axis is measured from O, whereas those of the other three axes are measured
from P. The argument works for *every* radial bend after 4L, even if the
direction of the fixed fourth foot is antipodal to the new diagonal.
-/

namespace Exterior

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def normSq (p : Point) : ℝ := sqLen p.x p.y p.z

def distSq (p r : Point) : ℝ := sqLen (p.x - r.x) (p.y - r.y) (p.z - r.z)

def pole (L : ℝ) : Point := ⟨L, L, L⟩

noncomputable def diagonal (q : ℝ) : Point := ⟨coord q, coord q, coord q⟩

def arm (L t : ℝ) : Fin 3 → Point
  | 0 => ⟨L - t, L, L⟩
  | 1 => ⟨L, L - t, L⟩
  | 2 => ⟨L, L, L - t⟩

/-- These two properties suffice for separation from the first three axes. -/
structure Radial (L : ℝ) (γ : ℝ → Point) : Prop where
  radius : ∀ q, 0 ≤ q → q ≤ 20 * L → normSq (γ q) = q ^ 2
  inner : ∀ q, 0 ≤ q → q ≤ 4 * L → γ q = diagonal q

variable {L t u : ℝ} {i j : Fin 3} {p r : Point} {γ : ℝ → Point}

theorem dist_comm (p r : Point) : distSq p r = distSq r p := by
  unfold distSq sqLen
  ring

theorem dist_self (p : Point) : distSq p p = 0 := by
  simp [distSq, sqLen]

theorem dist_bound (p r w : Point) :
    distSq p r ≤ 2 * (distSq p w + distSq r w) := by
  unfold distSq sqLen
  nlinarith only [sq_nonneg (p.x + r.x - 2 * w.x), sq_nonneg (p.y + r.y - 2 * w.y),
    sq_nonneg (p.z + r.z - 2 * w.z)]

theorem outer_margin (hp : normSq p ≤ 3 * L ^ 2) (hr : (4 * L) ^ 2 ≤ normSq r) :
    5 * L ^ 2 ≤ distSq p r := by
  unfold normSq sqLen at hp hr
  unfold distSq sqLen
  nlinarith only [hp, hr, sq_nonneg (2 * p.x - r.x), sq_nonneg (2 * p.y - r.y),
    sq_nonneg (2 * p.z - r.z)]

theorem arm_radius (L t : ℝ) (i : Fin 3) :
    distSq (pole L) (arm L t i) = t ^ 2 := by
  fin_cases i <;> simp [arm, pole, distSq, sqLen]

theorem arm_norm (i : Fin 3) (ht : 0 ≤ t) (ht' : t ≤ L) :
    normSq (arm L t i) ≤ 3 * L ^ 2 := by
  have h : (L - t) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) (by linarith)
  fin_cases i <;> simp [arm, normSq, sqLen] <;> linarith

theorem arm_arm_dist (L t u : ℝ) (hne : i ≠ j) :
    distSq (arm L t i) (arm L u j) = t ^ 2 + u ^ 2 := by
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | simp [distSq, arm, sqLen] <;> ring

theorem coord_offset (q L : ℝ) :
    coord (q - Real.sqrt 3 * L) = coord q - L := by
  unfold coord
  rw [sub_div, mul_div_cancel_left₀ L (by positivity : Real.sqrt 3 ≠ 0)]

theorem diagonal_radius (L q : ℝ) :
    distSq (pole L) (diagonal q) = (q - Real.sqrt 3 * L) ^ 2 := by
  have h := coord_sq (q - Real.sqrt 3 * L)
  rw [coord_offset] at h
  unfold distSq pole diagonal sqLen
  dsimp
  linarith

theorem arm_diagonal_dist (L t q : ℝ) (i : Fin 3) :
    distSq (arm L t i) (diagonal q) =
      t ^ 2 + (q - Real.sqrt 3 * L) ^ 2 + 2 * t * coord (q - Real.sqrt 3 * L) := by
  have h := coord_sq (q - Real.sqrt 3 * L)
  rw [coord_offset] at h ⊢
  fin_cases i <;> simp [arm, diagonal, distSq, sqLen] <;> linarith

/-- Label `none` denotes the fourth axis. -/
abbrev Param := Option (Fin 3) × ℝ

noncomputable def start (L : ℝ) : Option (Fin 3) → ℝ
  | none => Real.sqrt 3 * L + L / 3
  | some _ => L / 3

def stop (L : ℝ) : Option (Fin 3) → ℝ
  | none => 20 * L
  | some _ => L

def domain (L : ℝ) : Set Param := {v | start L v.1 ≤ v.2 ∧ v.2 ≤ stop L v.1}

def axis (L : ℝ) (γ : ℝ → Point) (v : Param) : Point :=
  match v.1 with
  | none => γ v.2
  | some i => arm L v.2 i

theorem start_before_bend (hL : 0 < L) :
    0 < start L none ∧ start L none < 3 * L := by
  change 0 < Real.sqrt 3 * L + L / 3 ∧ Real.sqrt 3 * L + L / 3 < 3 * L
  exact ⟨by positivity, by nlinarith only [mul_lt_mul_of_pos_right sqrt_three_bounds.2 hL, hL]⟩

theorem port_before_foot (hL : 0 < L) (k : Option (Fin 3)) :
    start L k < stop L k := by
  cases k with
  | none => change start L none < 20 * L; linarith [(start_before_bend hL).2]
  | some => change L / 3 < L; linarith

theorem Radial.bend_clear (hγ : Radial L γ) (hL : 0 < L)
    (hq : 4 * L ≤ q) (hq' : q ≤ 20 * L) (hp : normSq p ≤ 3 * L ^ 2) :
    5 * L ^ 2 ≤ distSq p (γ q) := by
  apply outer_margin hp
  rw [hγ.radius q (by linarith) hq']
  exact (sq_le_sq₀ (by positivity) (by linarith)).mpr hq

theorem Radial.port_unique (hγ : Radial L γ) (hL : 0 < L) {v : Param}
    (hv : v ∈ domain L) :
    (L / 3) ^ 2 ≤ distSq (pole L) (axis L γ v) ∧
    (distSq (pole L) (axis L γ v) = (L / 3) ^ 2 ↔ v.2 = start L v.1) := by
  rcases v with ⟨_ | i, t⟩
  · change start L none ≤ t ∧ t ≤ 20 * L at hv
    change (L / 3) ^ 2 ≤ distSq (pole L) (γ t) ∧
      (distSq (pole L) (γ t) = (L / 3) ^ 2 ↔ t = start L none)
    have ht : 0 ≤ t := (start_before_bend hL).1.le.trans hv.1
    rcases le_or_gt t (4 * L) with h | h
    · rw [hγ.inner t ht h, diagonal_radius]
      change Real.sqrt 3 * L + L / 3 ≤ t ∧ _ at hv
      have ht' : L / 3 ≤ t - Real.sqrt 3 * L := by linarith
      have hpos : 0 ≤ t - Real.sqrt 3 * L := by linarith
      refine ⟨(sq_le_sq₀ (by positivity) hpos).mpr ht', ?_⟩
      rw [sq_eq_sq₀ hpos (by positivity), start]
      constructor <;> intro ha <;> linarith
    · have hp : normSq (pole L) ≤ 3 * L ^ 2 := by
        simp [normSq, sqLen, pole]
        linarith
      have hm := hγ.bend_clear hL h.le hv.2 hp
      have hd : (L / 3) ^ 2 < distSq (pole L) (γ t) := by
        nlinarith only [hm, sq_pos_of_pos hL]
      exact ⟨hd.le, iff_of_false hd.ne' (by linarith [(start_before_bend hL).2])⟩
  · change L / 3 ≤ t ∧ t ≤ L at hv
    change (L / 3) ^ 2 ≤ distSq (pole L) (arm L t i) ∧
      (distSq (pole L) (arm L t i) = (L / 3) ^ 2 ↔ t = L / 3)
    rw [arm_radius]
    have ht : 0 ≤ t := by linarith
    exact ⟨(sq_le_sq₀ (by positivity) ht).mpr hv.1, sq_eq_sq₀ ht (by positivity)⟩

theorem Radial.arm_fourth_margin (hγ : Radial L γ) (hL : 0 < L) (i : Fin 3)
    (ht : L / 3 ≤ t) (ht' : t ≤ L) (hq : start L none ≤ q) (hq' : q ≤ 20 * L) :
    2 * (L / 3) ^ 2 ≤ distSq (arm L t i) (γ q) := by
  have ht0 : 0 ≤ t := by linarith
  rcases le_or_gt q (4 * L) with h | h
  · rw [hγ.inner q ((start_before_bend hL).1.le.trans hq) h, arm_diagonal_dist]
    change Real.sqrt 3 * L + L / 3 ≤ q at hq
    have hu : L / 3 ≤ q - Real.sqrt 3 * L := by linarith
    have hu0 : 0 ≤ q - Real.sqrt 3 * L := by linarith
    have hc : 0 ≤ coord (q - Real.sqrt 3 * L) := div_nonneg hu0 (by positivity)
    nlinarith only [(sq_le_sq₀ (by positivity) ht0).mpr ht, mul_nonneg ht0 hc,
      (sq_le_sq₀ (by positivity) hu0).mpr hu]
  · have hm := hγ.bend_clear hL h.le hq' (arm_norm i ht0 ht')
    nlinarith only [hm, sq_nonneg L]

theorem Radial.axes_separated (hγ : Radial L γ) (hL : 0 < L) {v w : Param}
    (hv : v ∈ domain L) (hw : w ∈ domain L) (hd : v.1 ≠ w.1) :
    2 * (L / 3) ^ 2 ≤ distSq (axis L γ v) (axis L γ w) := by
  rcases v with ⟨_ | i, t⟩ <;> rcases w with ⟨_ | j, u⟩
  · exact (hd rfl).elim
  · rw [dist_comm]
    exact hγ.arm_fourth_margin hL j hw.1 hw.2 hv.1 hv.2
  · exact hγ.arm_fourth_margin hL i hv.1 hv.2 hw.1 hw.2
  · change L / 3 ≤ t ∧ t ≤ L at hv
    change L / 3 ≤ u ∧ u ≤ L at hw
    change 2 * (L / 3) ^ 2 ≤ distSq (arm L t i) (arm L u j)
    rw [arm_arm_dist L t u (fun he => hd (congrArg some he))]
    linarith only [(sq_le_sq₀ (by positivity) (by linarith)).mpr hv.1,
      (sq_le_sq₀ (by positivity) (by linarith)).mpr hw.1]

/-- This includes thick sleeves of radius L/5, much larger than the
actual straight stem radii. -/
theorem Radial.sleeves_disjoint (hγ : Radial L γ) (hL : 0 < L) {v w : Param}
    (hv : v ∈ domain L) (hw : w ∈ domain L) (hd : v.1 ≠ w.1) (p : Point) :
    ¬ (distSq (axis L γ v) p ≤ (L / 5) ^ 2 ∧
       distSq (axis L γ w) p ≤ (L / 5) ^ 2) := by
  rintro ⟨ha, hb⟩
  nlinarith only [hγ.axes_separated hL hv hw hd, ha, hb,
    dist_bound (axis L γ v) (axis L γ w) p, sq_pos_of_pos hL]

theorem Radial.axes_injective (hγ : Radial L γ) (hL : 0 < L) :
    Set.InjOn (axis L γ) (domain L) := by
  intro v hv w hw he
  have h : v.1 = w.1 := by
    by_contra hd
    have hm := hγ.axes_separated hL hv hw hd
    rw [he, dist_self] at hm
    nlinarith only [hm, sq_pos_of_pos hL]
  rcases v with ⟨k, t⟩
  rcases w with ⟨l, u⟩
  change k = l at h
  subst l
  refine Prod.ext rfl ?_
  cases k with
  | none =>
    change start L none ≤ t ∧ t ≤ 20 * L at hv
    change start L none ≤ u ∧ u ≤ 20 * L at hw
    have ht : 0 ≤ t := (start_before_bend hL).1.le.trans hv.1
    have hu : 0 ≤ u := (start_before_bend hL).1.le.trans hw.1
    change γ t = γ u at he
    exact (sq_eq_sq₀ ht hu).mp (by rw [← hγ.radius t ht hv.2, ← hγ.radius u hu hw.2, he])
  | some i =>
    change L / 3 ≤ t ∧ t ≤ L at hv
    change L / 3 ≤ u ∧ u ≤ L at hw
    change arm L t i = arm L u i at he
    exact (sq_eq_sq₀ (by linarith : 0 ≤ t) (by linarith : 0 ≤ u)).mp
      (by rw [← arm_radius L t i, ← arm_radius L u i, he])

/-! ## The old sheets and the signed direction of the fixed foot

Write S = √3 v so its three entries have absolute value one. The omitted
plane is S · X = 20 L √3. The old double locus is the union of pairwise
intersections of this plane and the three coordinate planes.
-/

def Signs (S : Point) : Prop := |S.x| = 1 ∧ |S.y| = 1 ∧ |S.z| = 1

def height (S p : Point) : ℝ := S.x * p.x + S.y * p.y + S.z * p.z

def Below (L : ℝ) (S p : Point) : Prop := height S p < 20 * L * Real.sqrt 3

def InsideOctant (L : ℝ) (S p : Point) : Prop :=
  0 < p.x ∧ 0 < p.y ∧ 0 < p.z ∧ Below L S p

def OffDoubles (L : ℝ) (S p : Point) : Prop :=
  (p.x ≠ 0 ∧ p.y ≠ 0 ∧ p.z ≠ 0) ∨
    (Below L S p ∧ ((p.x ≠ 0 ∧ p.y ≠ 0) ∨ (p.y ≠ 0 ∧ p.z ≠ 0) ∨ (p.z ≠ 0 ∧ p.x ≠ 0)))

def OnBase (L : ℝ) (S p : Point) : Prop :=
  p.x = 0 ∨ p.y = 0 ∨ p.z = 0 ∨ height S p = 20 * L * Real.sqrt 3

variable {S : Point}

theorem components_le (hR : 0 ≤ R) (hp : normSq p ≤ R ^ 2) :
    |p.x| ≤ R ∧ |p.y| ≤ R ∧ |p.z| ≤ R := by
  unfold normSq sqLen at hp
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.y, sq_nonneg p.z]) hR,
         abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.x, sq_nonneg p.z]) hR,
         abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.x, sq_nonneg p.y]) hR⟩

theorem below_of_norm (hL : 0 < L) (hS : Signs S) (hp : normSq p ≤ (10 * L) ^ 2) :
    Below L S p := by
  obtain ⟨hx, hy, hz⟩ := components_le (by positivity) hp
  have h (a b : ℝ) (ha : |a| = 1) (hb : |b| ≤ 10 * L) : a * b ≤ 10 * L := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, ha, one_mul]
    exact hb
  unfold Below height
  nlinarith only [h _ _ hS.1 hx, h _ _ hS.2.1 hy, h _ _ hS.2.2 hz,
    mul_lt_mul_of_pos_right sqrt_three_bounds.1 hL]

/-- The entire closed ball is in the chosen octant and on the same side of
the omitted sheet as O. Its center connects within this octant to points
arbitrarily near O by the next theorem. -/
theorem ball_free (hL : 0 < L) (hS : Signs S) (hp : distSq (pole L) p ≤ (L / 3) ^ 2) :
    InsideOctant L S p := by
  have hj : normSq ⟨L - p.x, L - p.y, L - p.z⟩ ≤ (L / 3) ^ 2 := hp
  obtain ⟨hx, hy, hz⟩ := components_le (by positivity) hj
  dsimp at hx hy hz
  rw [abs_le] at hx hy hz
  refine ⟨by linarith, by linarith, by linarith, below_of_norm hL hS ?_⟩
  unfold normSq sqLen
  nlinarith only [sq_le_sq' (by linarith : -(2 * L) ≤ p.x) (by linarith),
    sq_le_sq' (by linarith : -(2 * L) ≤ p.y) (by linarith),
    sq_le_sq' (by linarith : -(2 * L) ≤ p.z) (by linarith), sq_nonneg L]

theorem octant_segment (hS : Signs S) (ht : 0 < t) (ht' : t ≤ L) :
    InsideOctant L S (pole t) := by
  refine ⟨ht, ht, ht, below_of_norm (ht.trans_le ht') hS ?_⟩
  simp [normSq, pole, sqLen]
  nlinarith only [(sq_le_sq₀ ht.le (ht.le.trans ht')).mpr ht', sq_nonneg L]

theorem arm_on_base_iff (hL : 0 < L) (hS : Signs S) (i : Fin 3)
    (ht : 0 ≤ t) (ht' : t ≤ L) :
    OffDoubles L S (arm L t i) ∧ (OnBase L S (arm L t i) ↔ t = L) := by
  have hl := below_of_norm hL hS
    (show normSq (arm L t i) ≤ (10 * L) ^ 2 by
      nlinarith only [arm_norm i ht ht', sq_nonneg L])
  constructor
  · refine Or.inr ⟨hl, ?_⟩
    fin_cases i <;> simp [arm, hL.ne']
  · have hn := ne_of_lt hl
    unfold OnBase
    rw [or_iff_left hn]
    fin_cases i <;> simp [arm, hL.ne', sub_eq_zero, eq_comm]

def scale (S : Point) (t : ℝ) : Point := ⟨S.x * t, S.y * t, S.z * t⟩

noncomputable def fixedRay (S : Point) (q : ℝ) : Point := scale S (coord q)

theorem norm_scale (S : Point) (t : ℝ) : normSq (scale S t) = normSq S * t ^ 2 := by
  simp [normSq, sqLen, scale]
  ring

theorem unit_sq {a : ℝ} (ha : |a| = 1) : a ^ 2 = 1 := by
  rw [← sq_abs, ha, one_pow]

theorem Signs.norm (hS : Signs S) : normSq S = 3 := by
  unfold normSq sqLen
  rw [unit_sq hS.1, unit_sq hS.2.1, unit_sq hS.2.2]
  norm_num

theorem Signs.fixed_radius (hS : Signs S) (q : ℝ) : normSq (fixedRay S q) = q ^ 2 := by
  rw [fixedRay, norm_scale, hS.norm, coord_sq]

theorem Signs.fixed_height (hS : Signs S) (q : ℝ) :
    height S (fixedRay S q) = q * Real.sqrt 3 := by
  have hs : 3 * coord q = q * Real.sqrt 3 := by
    unfold coord
    rw [← mul_div_assoc, div_eq_iff (by positivity : Real.sqrt 3 ≠ 0),
      mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  calc
    height S (fixedRay S q) = normSq S * coord q := by
      simp [height, fixedRay, scale, normSq, sqLen]
      ring
    _ = _ := by rw [hS.norm, hs]

theorem Signs.fixed_nonzero (hS : Signs S) (hq : 0 < q) :
    (fixedRay S q).x ≠ 0 ∧ (fixedRay S q).y ≠ 0 ∧ (fixedRay S q).z ≠ 0 := by
  have hc : 0 < coord q := div_pos hq (by positivity)
  have h (a : ℝ) (ha : |a| = 1) : a * coord q ≠ 0 := by
    exact mul_ne_zero (abs_pos.mp (by rw [ha]; norm_num)) hc.ne'
  exact ⟨h _ hS.1, h _ hS.2.1, h _ hS.2.2⟩

/-- During a turn, only one of the three unnormalized coordinates may
have absolute value smaller than one. -/
def OneTurn (w : Point) : Prop :=
  (|w.x| = 1 ∧ |w.y| = 1 ∧ |w.z| ≤ 1) ∨
  (|w.y| = 1 ∧ |w.z| = 1 ∧ |w.x| ≤ 1) ∨
  (|w.z| = 1 ∧ |w.x| = 1 ∧ |w.y| ≤ 1)

noncomputable def turn (w : Point) (q : ℝ) : Point :=
  scale w (q / Real.sqrt (normSq w))

variable {w : Point}

theorem OneTurn.norm_bounds (hw : OneTurn w) : 2 ≤ normSq w ∧ normSq w ≤ 3 := by
  have h (a : ℝ) (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
    nlinarith only [sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2]
  unfold normSq sqLen
  rcases hw with ⟨hx, hy, hz⟩ | ⟨hy, hz, hx⟩ | ⟨hz, hx, hy⟩
  · constructor <;> linarith [unit_sq hx, unit_sq hy, h _ hz, sq_nonneg w.z]
  · constructor <;> linarith [unit_sq hy, unit_sq hz, h _ hx, sq_nonneg w.x]
  · constructor <;> linarith [unit_sq hz, unit_sq hx, h _ hy, sq_nonneg w.y]

theorem OneTurn.radius (hw : OneTurn w) (q : ℝ) : normSq (turn w q) = q ^ 2 := by
  have hp : 0 < normSq w := by linarith [hw.norm_bounds.1]
  rw [turn, norm_scale, div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hp.ne']

/-- In the bending annulus two coordinate planes are at distance > 2L.
This is much more than the width of the fourth stem. -/
theorem OneTurn.clearance (hw : OneTurn w) (hL : 0 < L) (hq : 4 * L ≤ q) :
    (2 * L < |(turn w q).x| ∧ 2 * L < |(turn w q).y|) ∨
    (2 * L < |(turn w q).y| ∧ 2 * L < |(turn w q).z|) ∨
    (2 * L < |(turn w q).z| ∧ 2 * L < |(turn w q).x|) := by
  have hp : 0 < normSq w := by linarith [hw.norm_bounds.1]
  have hq' : 0 < q := by linarith
  have hden : Real.sqrt (normSq w) < 2 :=
    (Real.sqrt_lt hp.le (by norm_num)).mpr (by linarith [hw.norm_bounds.2])
  have ht : 2 * L < q / Real.sqrt (normSq w) := by
    rw [lt_div_iff₀ (Real.sqrt_pos_of_pos hp)]
    nlinarith only [hq, mul_lt_mul_of_pos_right hden hL]
  have h (a : ℝ) (ha : |a| = 1) : 2 * L < |a * (q / Real.sqrt (normSq w))| := by
    rw [abs_mul, ha, one_mul, abs_of_pos (div_pos hq' (Real.sqrt_pos_of_pos hp))]
    exact ht
  rcases hw with ⟨hx, hy, _⟩ | ⟨hy, hz, _⟩ | ⟨hz, hx, _⟩
  · exact Or.inl ⟨h _ hx, h _ hy⟩
  · exact Or.inr (Or.inl ⟨h _ hy, h _ hz⟩)
  · exact Or.inr (Or.inr ⟨h _ hz, h _ hx⟩)

/-- At the final slice the inner ray is positive, the outer ray is fixed
by the old fourth foot, and the transition changes one sign at a time. -/
structure FinalBend (L : ℝ) (S : Point) (γ : ℝ → Point) : Prop where
  signs : Signs S
  inner : ∀ q, 0 ≤ q → q ≤ 4 * L → γ q = diagonal q
  bend : ∀ q, 4 * L ≤ q → q ≤ 6 * L → ∃ w, OneTurn w ∧ γ q = turn w q
  outer : ∀ q, 6 * L ≤ q → q ≤ 20 * L → γ q = fixedRay S q

theorem FinalBend.radial (hb : FinalBend L S γ) : Radial L γ := by
  refine ⟨?_, hb.inner⟩
  intro q hq hq'
  rcases le_or_gt q (4 * L) with h | h
  · rw [hb.inner q hq h]
    unfold diagonal normSq sqLen
    dsimp
    linarith only [coord_sq q]
  rcases le_or_gt q (6 * L) with h' | h'
  · obtain ⟨w, hw, he⟩ := hb.bend q h.le h'
    rw [he, hw.radius]
  · rw [hb.outer q h'.le hq', hb.signs.fixed_radius]

theorem FinalBend.fourth_below (hb : FinalBend L S γ) (hL : 0 < L)
    (hq : 0 ≤ q) (hq' : q < 20 * L) : Below L S (γ q) := by
  rcases le_or_gt q (6 * L) with h | h
  · apply below_of_norm hL hb.signs
    rw [hb.radial.radius q hq hq'.le]
    exact (sq_le_sq₀ hq (by positivity)).mpr (by linarith)
  · unfold Below
    rw [hb.outer q h.le hq'.le, hb.signs.fixed_height]
    exact mul_lt_mul_of_pos_right hq' (by positivity)

theorem FinalBend.off_doubles (hb : FinalBend L S γ) (hL : 0 < L)
    {v : Param} (hv : v ∈ domain L) : OffDoubles L S (axis L γ v) := by
  rcases v with ⟨_ | i, t⟩
  · change start L none ≤ t ∧ t ≤ 20 * L at hv
    have ht := (start_before_bend hL).1.trans_le hv.1
    change OffDoubles L S (γ t)
    rcases le_or_gt t (4 * L) with h | h
    · rw [hb.inner t ht.le h]
      have hc : 0 < coord t := div_pos ht (by positivity)
      exact Or.inl ⟨hc.ne', hc.ne', hc.ne'⟩
    rcases le_or_gt t (6 * L) with h' | h'
    · refine Or.inr ⟨hb.fourth_below hL ht.le (by linarith), ?_⟩
      obtain ⟨w, hw, he⟩ := hb.bend t h.le h'
      rw [he]
      have hn {a : ℝ} (ha : 2 * L < |a|) : a ≠ 0 := abs_pos.mp (by linarith)
      rcases hw.clearance hL h.le with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hz, hx⟩
      · exact Or.inl ⟨hn hx, hn hy⟩
      · exact Or.inr (Or.inl ⟨hn hy, hn hz⟩)
      · exact Or.inr (Or.inr ⟨hn hz, hn hx⟩)
    · rw [hb.outer t h'.le hv.2]
      exact Or.inl (hb.signs.fixed_nonzero ht)
  · change L / 3 ≤ t ∧ t ≤ L at hv
    exact (arm_on_base_iff hL hb.signs i (by linarith) hv.2).1

theorem FinalBend.feet_regular (hb : FinalBend L S γ) (hL : 0 < L)
    (k : Option (Fin 3)) :
    OffDoubles L S (axis L γ (k, stop L k)) ∧ OnBase L S (axis L γ (k, stop L k)) := by
  refine ⟨hb.off_doubles hL ⟨(port_before_foot hL k).le, le_rfl⟩, ?_⟩
  cases k with
  | none =>
    change OnBase L S (γ (20 * L))
    rw [hb.outer _ (by linarith) le_rfl]
    exact Or.inr (Or.inr (Or.inr (hb.signs.fixed_height _)))
  | some i =>
    exact (arm_on_base_iff hL hb.signs i hL.le le_rfl).2.mpr rfl

/-! ## The stated sign-by-sign bend satisfies these conditions

Only the values of the step are needed here. Its derivatives are relevant
to immersion and transverse crossings, which are separate checks.
-/

structure StepValues (f : ℝ → ℝ) : Prop where
  range : ∀ t, 0 ≤ f t ∧ f t ≤ 1
  low : ∀ t, t ≤ 0 → f t = 0
  high : ∀ t, 1 ≤ t → f t = 1

def swing (f : ℝ → ℝ) (a t : ℝ) : ℝ := a + (1 - a) * f t

def raw (f : ℝ → ℝ) (S : Point) (t : ℝ) : Point :=
  ⟨swing f S.x (3 * t), swing f S.y (3 * t - 1), swing f S.z (3 * t - 2)⟩

noncomputable def finalAxis (L : ℝ) (f : ℝ → ℝ) (S : Point) (q : ℝ) : Point :=
  turn (raw f S (f ((6 * L - q) / (2 * L)))) q

variable {f : ℝ → ℝ}

theorem StepValues.left (hf : StepValues f) (a : ℝ) (ht : t ≤ 0) :
    swing f a t = a := by simp [swing, hf.low t ht]

theorem StepValues.right (hf : StepValues f) (a : ℝ) (ht : 1 ≤ t) :
    swing f a t = 1 := by simp [swing, hf.high t ht]

theorem StepValues.bound (hf : StepValues f) {a : ℝ} (ha : |a| = 1) (t : ℝ) :
    |swing f a t| ≤ 1 := by
  have hr := hf.range t
  unfold swing
  rcases (abs_eq zero_le_one).mp ha with h | h <;> rw [h] <;>
    exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem StepValues.oneTurn (hf : StepValues f) (hS : Signs S) (t : ℝ) :
    OneTurn (raw f S t) := by
  unfold OneTurn raw
  dsimp
  rcases le_or_gt (3 * t) 1 with h | h
  · rw [hf.left _ (by linarith : 3 * t - 1 ≤ 0),
        hf.left _ (by linarith : 3 * t - 2 ≤ 0)]
    exact Or.inr (Or.inl ⟨hS.2.1, hS.2.2, hf.bound hS.1 _⟩)
  rw [hf.right _ h.le, abs_one]
  rcases le_or_gt (3 * t) 2 with h' | h'
  · rw [hf.left _ (by linarith : 3 * t - 2 ≤ 0)]
    exact Or.inr (Or.inr ⟨hS.2.2, rfl, hf.bound hS.2.1 _⟩)
  · rw [hf.right _ (by linarith : 1 ≤ 3 * t - 1), abs_one]
    exact Or.inl ⟨rfl, rfl, hf.bound hS.2.2 _⟩

theorem StepValues.final_bend (hf : StepValues f) (hL : 0 < L) (hS : Signs S) :
    FinalBend L S (finalAxis L f S) := by
  refine ⟨hS, ?_, ?_, ?_⟩
  · intro q _ hq
    have ht : 1 ≤ (6 * L - q) / (2 * L) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * L)]
      linarith
    have he : raw f S 1 = pole 1 := by
      unfold raw
      rw [hf.right _ (by norm_num : (1 : ℝ) ≤ 3 * 1),
          hf.right _ (by norm_num : (1 : ℝ) ≤ 3 * 1 - 1),
          hf.right _ (by norm_num : (1 : ℝ) ≤ 3 * 1 - 2)]
      rfl
    have hp : Signs (pole 1) := by simp [Signs, pole]
    rw [finalAxis, hf.high _ ht, he, turn, hp.norm]
    simp [scale, pole, diagonal, coord]
  · intro q _ _
    exact ⟨_, hf.oneTurn hS _, rfl⟩
  · intro q hq _
    have ht : (6 * L - q) / (2 * L) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have he : raw f S 0 = S := by
      unfold raw
      rw [hf.left _ (by norm_num : (3 : ℝ) * 0 ≤ 0),
          hf.left _ (by norm_num : (3 : ℝ) * 0 - 1 ≤ 0),
          hf.left _ (by norm_num : (3 : ℝ) * 0 - 2 ≤ 0)]
    rw [finalAxis, hf.low _ ht, he, turn, hS.norm]
    rfl

/-- A stem of positive width meets the ball boundary a little before its
core does. The whole intersection lies well inside the radius-L/5 sleeve
about the core port. Here t is the distance along a ray from P and R is
the radius of its circular normal section. -/
theorem surface_port (hL : 0 < L) (hR : 0 ≤ R) (hR' : R ≤ L / 100) :
    ∃ t, L / 4 < t ∧ t ≤ L / 3 ∧
      (t - L / 3) ^ 2 + R ^ 2 < (L / 5) ^ 2 ∧
      ∀ u, 0 ≤ u → (u ^ 2 + R ^ 2 = (L / 3) ^ 2 ↔ u = t) := by
  have hr2 := (sq_le_sq₀ hR (by positivity)).mpr hR'
  have hgap : (L / 4) ^ 2 < (L / 3) ^ 2 - R ^ 2 := by
    nlinarith only [hr2, sq_pos_of_pos hL]
  let t := Real.sqrt ((L / 3) ^ 2 - R ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t ^ 2 = (L / 3) ^ 2 - R ^ 2 := Real.sq_sqrt ((sq_nonneg _).trans hgap.le)
  have hlo : L / 4 < t := (sq_lt_sq₀ (by positivity) ht).mp (by linarith)
  have hhi : t ≤ L / 3 := le_of_sq_le_sq (by nlinarith [sq_nonneg R]) (by positivity)
  refine ⟨t, hlo, hhi, ?_, ?_⟩
  · have hm : (t - L / 3) ^ 2 ≤ (L / 12) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith only [hm, hr2, sq_pos_of_pos hL]
  · intro u hu
    rw [← sq_eq_sq₀ hu ht]
    constructor <;> intro h <;> linarith

theorem Radial.outer_sleeve_clear (hγ : Radial L γ) (hL : 0 < L)
    (hq : 4 * L ≤ q) (hq' : q ≤ 20 * L) (hp : distSq (γ q) p ≤ (L / 5) ^ 2) :
    (L / 3) ^ 2 < distSq (pole L) p := by
  have h0 : normSq (pole L) ≤ 3 * L ^ 2 := by
    simp [normSq, sqLen, pole]
    linarith
  nlinarith only [hγ.bend_clear hL hq hq' h0, hp, dist_bound (pole L) (γ q) p,
    sq_pos_of_pos hL]

/-- Combined endpoint certificate. In particular the four disjoint
intervals can be used without moving a foot. -/
theorem endpoint_axes (hL : 0 < L) (hf : StepValues f) (hS : Signs S) :
    let A := axis L (finalAxis L f S)
    Set.InjOn A (domain L) ∧
    (∀ v ∈ domain L, OffDoubles L S (A v) ∧
      (L / 3) ^ 2 ≤ distSq (pole L) (A v) ∧
      (distSq (pole L) (A v) = (L / 3) ^ 2 ↔ v.2 = start L v.1)) ∧
    (∀ k, OffDoubles L S (A (k, stop L k)) ∧ OnBase L S (A (k, stop L k))) ∧
    (∀ v ∈ domain L, ∀ w ∈ domain L, v.1 ≠ w.1 →
      2 * (L / 3) ^ 2 ≤ distSq (A v) (A w)) := by
  have hb := hf.final_bend hL hS
  exact ⟨hb.radial.axes_injective hL,
    fun _ hv => ⟨hb.off_doubles hL hv, hb.radial.port_unique hL hv⟩,
    hb.feet_regular hL, fun _ hv _ hw hd => hb.radial.axes_separated hL hv hw hd⟩

end Exterior
end MarkedTips

#print axioms MarkedTips.quadruple_iff
#print axioms MarkedTips.terminal_loci
#print axioms MarkedTips.eight_after_splicing
#print axioms MarkedTips.tips_transverse
#print axioms MarkedTips.pair_bubble_transverse
#print axioms MarkedTips.tip_bubble_gram
#print axioms MarkedTips.both_matching_parities
#print axioms MarkedTips.Exterior.ball_free
#print axioms MarkedTips.Exterior.endpoint_axes
#print axioms MarkedTips.Exterior.surface_port
#print axioms MarkedTips.Exterior.Radial.sleeves_disjoint
