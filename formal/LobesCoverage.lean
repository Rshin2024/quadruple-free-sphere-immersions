import LobesFit

/-!
# Complete coverage of the two circular caps and the connecting cylinder

These image equalities include the outer poles and the rims. The
rounding neighborhoods in Round.Small account for the two remaining
short intervals of the meridian.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Function Topology
open scoped ContDiff

variable (R : Round) {s : ℝ} {Z : Y}

theorem latitude_lift (hx : R.X s = Z.1)
    (hr : (1-s^2)*R.B s^2 = Z.2.1^2+Z.2.2^2) :
    ∃ x : S, lat x = s ∧ R.surface x = Z := by
  let Q : Y := (s,Z.2.1/R.B s,Z.2.2/R.B s)
  have hq : TestSpheres.sq Q = 1 := by
    simp only [TestSpheres.sq,Q,div_pow]
    rw [add_assoc,← add_div,← hr,mul_div_cancel_right₀ _ (pow_ne_zero 2 (R.B_positive s).ne')]
    ring
  have hv : ‖vector Q‖ = 1 := by
    have he := TestSpheres.coordinates_sq (vector Q)
    rw [coord_vec,hq] at he
    nlinarith [norm_nonneg (vector Q)]
  let x : S := ⟨vector Q,mem_sphere_zero_iff_norm.mpr hv⟩
  have hX : outward x = Q := coord_vec Q
  refine ⟨x,congrArg Prod.fst hX,?_⟩
  rw [surface,revolve,comp_apply,hX]
  simp only [profile,Q]
  exact Prod.ext hx (Prod.ext (mul_div_cancel₀ _ (R.B_positive s).ne')
    (mul_div_cancel₀ _ (R.B_positive s).ne'))

def rightCap (Z : Y) := R.X (R.m+R.d) ≤ Z.1 ∧ TestSpheres.sq (Z-(R.c,0,0)) = 1
def leftCap (Z : Y) := Z.1 ≤ -R.X (R.m+R.d) ∧ TestSpheres.sq (Z-(-R.c,0,0)) = 1
def middle (Z : Y) := |Z.1| ≤ -R.X (R.m-R.d) ∧ Z.2.1^2 + Z.2.2^2 = R.b^2

theorem right_image : R.surface '' {x | R.m+R.d ≤ lat x} = {Z | R.rightCap Z} := by
  ext Z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change R.m+R.d ≤ lat x at hx
    have hb : R.m+R.d ∈ Icc R.m 1 := ⟨by linarith [R.width],R.end_band.le⟩
    exact ⟨R.X_increasing.monotoneOn hb ⟨hb.1.trans hx,(lat_bounds x).2⟩ hx,R.right_sphere hx⟩
  rintro ⟨hx,hq⟩
  simp only [TestSpheres.sq,Prod.fst_sub,Prod.snd_sub,sub_zero] at hq
  have hu : Z.1 ≤ R.X 1 := by
    rw [R.X_pole]
    nlinarith [sq_nonneg Z.2.1,sq_nonneg Z.2.2]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc R.end_band.le
    R.X_smooth.continuous.continuousOn ⟨hx,hu⟩
  have hl := R.cap_right hs.1
  rw [he] at hl
  obtain ⟨x,hx',hX⟩ := R.latitude_lift he (by linarith)
  exact ⟨x,by simpa only [Set.mem_ofPred_eq,hx'] using hs.1,hX⟩

theorem left_image : R.surface '' {x | lat x ≤ -(R.m+R.d)} = {Z | R.leftCap Z} := by
  ext Z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change lat x ≤ -(R.m+R.d) at hx
    have hb : R.m+R.d ∈ Icc R.m 1 := ⟨by linarith [R.width],R.end_band.le⟩
    have hh : R.m+R.d ≤ -lat x := by linarith
    have hg := R.X_increasing.monotoneOn hb ⟨hb.1.trans hh,by linarith [(lat_bounds x).1]⟩ hh
    rw [R.X_odd] at hg
    exact ⟨by rw [R.first_coord]; linarith,R.left_sphere hx⟩
  rintro ⟨hx,hq⟩
  simp only [TestSpheres.sq,Prod.fst_sub,Prod.snd_sub,sub_zero] at hq
  have hl : R.X (R.m+R.d) ≤ -Z.1 := by linarith
  have hu : -Z.1 ≤ R.X 1 := by
    rw [R.X_pole]
    nlinarith [sq_nonneg Z.2.1,sq_nonneg Z.2.2]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc R.end_band.le
    R.X_smooth.continuous.continuousOn ⟨hl,hu⟩
  have hs' : -s ≤ -(R.m+R.d) := neg_le_neg hs.1
  have he' : R.X (-s) = Z.1 := by rw [R.X_odd,he,neg_neg]
  have hh := R.cap_left hs'
  rw [he'] at hh
  obtain ⟨x,hx',hX⟩ := R.latitude_lift he' (by linarith)
  exact ⟨x,by simpa only [Set.mem_ofPred_eq,hx'] using hs',hX⟩

theorem middle_image : R.surface '' {x | |lat x| ≤ R.m-R.d} = {Z | R.middle Z} := by
  have hm : 0 < R.m-R.d := by linarith [R.turning,R.narrow]
  ext Z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change |lat x| ≤ R.m-R.d at hx
    have hu : R.m-R.d ∈ Icc 0 R.m := ⟨hm.le,by linarith [R.width]⟩
    have hi : |lat x| ∈ Icc (0:ℝ) R.m := ⟨abs_nonneg _,hx.trans hu.2⟩
    have he := R.X_decreasing.antitoneOn hi hu hx
    have hn := R.X_decreasing.antitoneOn ⟨le_rfl,R.turning.le⟩ hi hi.1
    rw [R.X_midpoint] at hn
    exact ⟨by rw [R.first_coord,← R.X_abs,abs_of_nonpos hn]; exact neg_le_neg he,
      by rw [R.radial_coord,R.height_flat hx]⟩
  rintro ⟨hx,hq⟩
  have hl : Z.1 ∈ Icc (R.X (R.m-R.d)) (R.X (-(R.m-R.d))) := by
    rw [R.X_odd]; rw [abs_le] at hx; constructor <;> linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (show -(R.m-R.d) ≤ R.m-R.d by linarith)
    R.X_smooth.continuous.continuousOn hl
  have hh := abs_le.mpr hs
  have hu : s^2 ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg s) zero_le_one).mpr (by linarith [R.width,R.small])
    simpa [sq_abs] using h
  obtain ⟨x,hx',hX⟩ := R.latitude_lift he
    (by rw [← R.height_sq hu,R.height_flat hh,hq])
  exact ⟨x,by simpa only [Set.mem_ofPred_eq,hx'] using hh,hX⟩

end SphereQ.Lobes.Round
