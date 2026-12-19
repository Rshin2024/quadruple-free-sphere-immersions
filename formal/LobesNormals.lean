import LobesPolynomial

/-!
# Coorientation, transverse double circle and the inner loop
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology
open TestSpheres (det)
open scoped ContDiff Manifold

variable {X U V : Y} {a : ℝ} {x y : S}

theorem cross_parallel (hx : TestSpheres.sq X = 1) (hu : dot X U = 0) (hv : dot X V = 0) :
    WallSwitch.cross U V = det X U V • X := by
  let L := WallSwitch.cross U V
  have hc : WallSwitch.cross X L = 0 := by
    unfold dot at hu hv
    apply Prod.ext
    · simp only [WallSwitch.cross,L,Prod.fst_zero]
      linear_combination U.1 * hv - V.1 * hu
    apply Prod.ext
    · simp only [WallSwitch.cross,L,Prod.snd_zero,Prod.fst_zero]
      linear_combination U.2.1 * hv - V.2.1 * hu
    · simp only [WallSwitch.cross,L,Prod.snd_zero]
      linear_combination U.2.2 * hv - V.2.2 * hu
  have h₁ : X.2.1*L.2.2-X.2.2*L.2.1 = 0 := congrArg Prod.fst hc
  have h₂ : X.2.2*L.1-X.1*L.2.2 = 0 := congrArg (fun Z : Y => Z.2.1) hc
  have h₃ : X.1*L.2.1-X.2.1*L.1 = 0 := congrArg (fun Z : Y => Z.2.2) hc
  rw [Mount.det_cross]
  change L = dot X L • X
  unfold TestSpheres.sq at hx
  apply Prod.ext
  · simp only [dot,Prod.smul_fst,smul_eq_mul]
    linear_combination -L.1*hx + X.2.2*h₂ - X.2.1*h₃
  apply Prod.ext
  · simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -L.2.1*hx + X.1*h₃ - X.2.2*h₁
  · simp only [dot,Prod.smul_snd,smul_eq_mul]
    linear_combination -L.2.2*hx + X.2.1*h₁ - X.1*h₂

theorem image_cross (A B : ℝ → ℝ) (hx : TestSpheres.sq X = 1)
    (hu : dot X U = 0) (hv : dot X V = 0) :
    WallSwitch.cross (speed A B X U) (speed A B X V) =
      (B X.1 * det X U V) • normal A B X := by
  let q := det X U V
  have hc := cross_parallel hx hu hv
  have h₁ : U.2.1*V.2.2-U.2.2*V.2.1 = q*X.1 := congrArg Prod.fst hc
  have h₂ : U.2.2*V.1-U.1*V.2.2 = q*X.2.1 := congrArg (fun Z : Y => Z.2.1) hc
  have h₃ : U.1*V.2.1-U.2.1*V.1 = q*X.2.2 := congrArg (fun Z : Y => Z.2.2) hc
  unfold TestSpheres.sq at hx
  change _ = (B X.1 * q) • normal A B X
  apply Prod.ext
  · simp only [WallSwitch.cross,speed,normal,Prod.smul_fst,smul_eq_mul]
    linear_combination (B X.1)^2*h₁ - B X.1*deriv B X.1*X.2.1*h₂ -
      B X.1*deriv B X.1*X.2.2*h₃ - B X.1*deriv B X.1*q*hx
  apply Prod.ext
  · simp only [WallSwitch.cross,speed,normal,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    linear_combination deriv A X.1*B X.1*h₂
  · simp only [WallSwitch.cross,speed,normal,Prod.smul_snd,smul_eq_mul]
    linear_combination deriv A X.1*B X.1*h₃

def outwardField (a : ℝ) (x : S) := normal (axial a) gain (outward x)

theorem normal_formula (a : ℝ) (x : S) :
    outwardField a x = (3*lat x*(lat x ^ 2 - 1/2),
      (3*lat x ^ 2-a)*(outward x).2.1,(3*lat x ^ 2-a)*(outward x).2.2) := by
  simp [outwardField,normal,axial_deriv,gain_deriv,gain,lat]
  ring

/-- The cross product in any positive tangent basis is a positive
multiple of this normal. The derivative is the one of the smooth
ambient polynomial restricted to the sphere. -/
theorem coorientation (a : ℝ) (x : S) (hu : dot (outward x) U = 0) (hv : dot (outward x) V = 0)
    (hi : 0 < det (outward x) U V) :
    let differential := fderiv ℝ (profile (axial a) gain) (outward x)
    ∃ r > (0:ℝ), WallSwitch.cross (differential U) (differential V) = r • outwardField a x := by
  dsimp only
  rw [profile_derivative (axial_smooth _) gain_smooth,
    profile_derivative (axial_smooth _) gain_smooth]
  exact ⟨_,mul_pos (gain_pos _) hi,image_cross _ _ (unit_sq x) hu hv⟩

theorem outside_lobe (ha : 0 < a) (hs : a ≤ lat x ^ 2) (ht : lat x ^ 2 < 1) :
    0 < dot (outwardField a x) (0,(lobe a x).2) := by
  have hr : 0 < (outward x).2.1 ^ 2 + (outward x).2.2 ^ 2 := by
    have he := unit_sq x
    unfold TestSpheres.sq at he
    unfold lat at ht
    linarith
  rw [normal_formula]
  change 0 < _ * (0:ℝ) + _ * (gain (lat x) * (outward x).2.1) +
    _ * (gain (lat x) * (outward x).2.2)
  have hp := mul_pos (mul_pos (show 0 < 3*lat x^2-a by linarith) (gain_pos (lat x))) hr
  linarith only [hp]

theorem outward_poles (a : ℝ) (hx : lat x ^ 2 = 1) :
    0 < lat x * (outwardField a x).1 := by
  rw [normal_formula]
  dsimp
  nlinarith

theorem double_transverse (ha : 0 < a) (hu : a < 1/2) (hne : x ≠ y) (he : lobe a x = lobe a y)
    (c d : ℝ) (hd : c • outwardField a x + d • outwardField a y = 0) :
    c = 0 ∧ d = 0 := by
  obtain ⟨hxy,hx⟩ := double_latitudes ha hu hne he
  have hy : lat y ^ 2 = a := by simpa [hxy] using hx
  have hxy' : (outward x).2 = (outward y).2 := by
    have hv : gain (lat x) • (outward x).2 = gain (lat y) • (outward y).2 :=
      congrArg Prod.snd he
    rw [show gain (lat y) = gain (lat x) by rw [gain,gain,hy,hx]] at hv
    exact smul_right_injective _ (gain_pos _).ne' hv
  rw [normal_formula,normal_formula,hx,hy,hxy',hxy] at hd
  have h0 := congrArg Prod.fst hd
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_zero] at h0
  have hn : lat y ≠ 0 := by intro hz; rw [hz] at hy; linarith
  have hc : c = d := by
    apply mul_left_cancel₀ (show 3*lat y*(a-1/2) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) hn) (sub_ne_zero.mpr hu.ne))
    linear_combination -h0
  subst d
  have hd' := congrArg Prod.snd hd
  have hsum : (4*a*c) • (outward y).2 = 0 := by
    apply Prod.ext
    · have h1 := congrArg Prod.fst hd'
      simp only [Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,
        Prod.fst_zero,Prod.snd_zero,smul_eq_mul] at h1 ⊢
      linarith
    · have h2 := congrArg Prod.snd hd'
      simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_zero,smul_eq_mul] at h2 ⊢
      linarith
  have hr : (outward y).2 ≠ 0 := by
    intro h
    have hh := unit_sq y
    unfold lat at hy
    simp only [TestSpheres.sq,h,hy,Prod.fst_zero,Prod.snd_zero] at hh
    linarith
  have hz := (mul_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hr)).resolve_left
    (by positivity)
  exact ⟨hz,hz⟩

end SphereQ.Lobes
