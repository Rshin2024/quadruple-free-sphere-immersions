import LobesInterpolate

/-!
# The graph of the rounded meridian

Over a nonpositive axial value on the right half, the two possible
parameters occur on opposite sides of the turn. Their radii are
strictly ordered by the weights. Across the two halves the right circle
is strictly higher at every positive axial value. The only coincidence
is therefore at the central crossing of the two circular arcs.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Function Topology
open scoped ContDiff

variable (R : Round) {s t : ℝ} {x y : S}

def height (s : ℝ) := Real.sqrt (1-s^2) * R.B s
def meridian (s : ℝ) := (R.X s,R.height s)
def ideal (s : ℝ) := Real.sqrt (R.circularSq s)
def crossing := Real.sqrt R.A
def doubleRing := {Z : Y | Z.1 = 0 ∧ Z.2.1^2 + Z.2.2^2 = 1-R.c^2}

theorem height_even (s : ℝ) : R.height (-s) = R.height s := by
  rw [height,height,R.B_even,neg_sq]

theorem height_abs (s : ℝ) : R.height |s| = R.height s := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,R.height_even]

theorem X_abs (s : ℝ) : |R.X (|s|)| = |R.X s| := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,R.X_odd,abs_neg]

theorem height_nonneg (s : ℝ) : 0 ≤ R.height s :=
  mul_nonneg (Real.sqrt_nonneg _) (R.B_positive s).le

theorem height_pos (hs : |s| < 1) : 0 < R.height s := by
  have he := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hs
  rw [sq_abs,one_pow] at he
  exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr he)) (R.B_positive s)

theorem height_sq (hs : s^2 ≤ 1) : R.height s ^ 2 = (1-s^2)*R.B s ^ 2 := by
  rw [height,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hs)]

theorem height_flat (hs : |s| ≤ R.m-R.d) : R.height s = R.b := by
  have hh : |s| < 1 := by linarith [R.small,R.width]
  rw [height,R.B_flat hs,R.cylinder_radius (abs_lt.mp hh).1 (abs_lt.mp hh).2]

theorem ideal_eq (hs : s ∈ Icc (0:ℝ) 1) :
    R.ideal s = Real.sqrt (1-s^2) * R.arc s := by
  rw [ideal,← R.arc_circle hs.1,Real.sqrt_mul (by nlinarith [hs.1,hs.2]),
    Real.sqrt_sq (R.arc_positive hs.1).le]

theorem ideal_sq (hs : s ∈ Icc (0:ℝ) 1) : R.ideal s ^ 2 = R.circularSq s := by
  rw [ideal,Real.sq_sqrt]
  rw [← R.arc_circle hs.1]
  exact mul_nonneg (by nlinarith [hs.1,hs.2]) (sq_nonneg _)

theorem ideal_above (hs : s ∈ Icc (0:ℝ) 1) (hx : R.X s ≤ 0) : R.b < R.ideal s := by
  apply (sq_lt_sq₀ R.stem.le (show 0 ≤ R.ideal s from Real.sqrt_nonneg _)).mp
  rw [R.ideal_sq hs]
  exact R.circle_above hs.1 hx

theorem height_arc (hs : s ∈ Icc (0:ℝ) 1) (hc : R.m+R.d ≤ s) : R.height s = R.ideal s := by
  rw [height,R.ideal_eq hs,B,abs_of_nonneg hs.1,R.half_arc hc]

theorem height_formula (hs : s ∈ Icc (0:ℝ) 1) :
    R.height s = R.b + R.weight s * (R.ideal s - R.b) := by
  rcases le_or_gt (R.m+R.d) s with h|h
  · rw [R.height_arc hs h,R.weight_arc h]; ring
  rw [height,B,abs_of_nonneg hs.1,half,R.ideal_eq hs]
  linear_combination (1-R.weight s)*R.cylinder_radius (by linarith [hs.1] : -1 < s)
    (h.trans R.end_band)

theorem height_le (hs : s ∈ Icc (0:ℝ) 1) (hx : R.X s ≤ 0) : R.height s ≤ R.ideal s := by
  rw [R.height_formula hs]
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr (R.ideal_above hs hx).le) (R.weight_bounds s).2]

theorem higher (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : R.X s = R.X t) (hlt : s < t) : R.height s < R.height t := by
  have hm : s < R.m := by
    by_contra! hn
    exact (R.X_increasing ⟨hn,hs.2⟩ ⟨hn.trans hlt.le,ht.2⟩ hlt).ne hx
  have hn : R.m < t := by
    by_contra! hh
    exact (R.X_decreasing ⟨hs.1,hlt.le.trans hh⟩ ⟨ht.1,hh⟩ hlt).ne hx.symm
  have hneg : R.X s ≤ 0 := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h,R.X_midpoint]
    exact (R.X_neg h (by linarith [R.width])).le
  have he : R.ideal t = R.ideal s := by rw [ideal,ideal,circularSq,circularSq,hx]
  rw [R.height_formula hs,R.height_formula ht,he]
  have hw := (R.weight_left hm).2.trans (R.weight_right hn).1
  exact add_lt_add_right (mul_lt_mul_of_pos_right hw (sub_pos.mpr (R.ideal_above hs hneg))) _

theorem across (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : R.X s = -R.X t) (hpos : 0 < R.X s) : R.height t < R.height s := by
  have hcut : R.m+R.d ≤ s := by
    by_contra! hn
    rcases hs.1.eq_or_lt with h|h
    · rw [← h,R.X_midpoint] at hpos; exact lt_irrefl _ hpos
    exact (R.X_neg h hn.le).not_ge hpos.le
  have he : R.ideal t < R.ideal s := by
    apply (sq_lt_sq₀ (show 0 ≤ R.ideal t from Real.sqrt_nonneg _)
      (show 0 ≤ R.ideal s from Real.sqrt_nonneg _)).mp
    rw [R.ideal_sq ht,R.ideal_sq hs,circularSq,circularSq,← neg_eq_iff_eq_neg.mpr hx]
    nlinarith [mul_pos R.center hpos]
  rw [R.height_arc hs hcut]
  exact (R.height_le ht (by linarith)).trans_lt he

theorem half_injective (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : |R.X s| = |R.X t|) (hh : R.height s = R.height t) : s = t := by
  have he : R.X s = R.X t := by
    rcases abs_eq_abs.mp hx with h|h
    · exact h
    rcases lt_trichotomy (R.X s) 0 with h₀|h₀|h₀
    · exact ((R.across ht hs (by linarith) (by linarith)).ne hh).elim
    · linarith
    exact ((R.across hs ht h h₀).ne hh.symm).elim
  rcases lt_trichotomy s t with h|h|h
  · exact ((R.higher hs ht he h).ne hh).elim
  · exact h
  exact ((R.higher ht hs he.symm h).ne hh.symm).elim

theorem first_coord (x : S) : (R.surface x).1 = R.X (lat x) := rfl

theorem radial_coord (x : S) :
    (R.surface x).2.1^2 + (R.surface x).2.2^2 = R.height (lat x)^2 := by
  rw [R.height_sq (lat_sq x)]
  simp only [surface,revolve,Function.comp_apply,profile,lat]
  have h := unit_sq x
  unfold TestSpheres.sq at h
  linear_combination R.B (outward x).1 ^ 2 * h

theorem two_heights (hne : x ≠ y) (he : R.surface x = R.surface y) :
    lat x = -lat y ∧ lat x^2 = R.A := by
  have hl : R.X (lat x) = R.X (lat y) := congrArg Prod.fst he
  have hh : R.height (lat x) = R.height (lat y) := by
    apply (sq_eq_sq₀ (R.height_nonneg _) (R.height_nonneg _)).mp
    rw [← R.radial_coord x,← R.radial_coord y,he]
  have ha : |lat x| = |lat y| :=
    R.half_injective ⟨abs_nonneg _,abs_le.mpr (lat_bounds _)⟩
      ⟨abs_nonneg _,abs_le.mpr (lat_bounds _)⟩
      (by rw [R.X_abs,R.X_abs,hl]) (by rw [R.height_abs,R.height_abs,hh])
  have hn : lat x ≠ lat y := fun h => hne (same_latitude R.B_positive h he)
  have hs := (abs_eq_abs.mp ha).resolve_left hn
  have hx := same_axial (mul_left_cancel₀ R.positive.ne' hl) hn
  exact ⟨hs,by rw [hs] at hx ⊢; linarith⟩

end SphereQ.Lobes.Round
