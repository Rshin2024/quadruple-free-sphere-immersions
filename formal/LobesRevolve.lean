import SphereParity
import OrientationRank

/-!
# Smooth revolutions of a sphere in latitude coordinates

Write x=(s,y,z) on the unit sphere. The map (A(s),B(s)y,B(s)z)
is parametrized by the original smooth sphere even at the two poles.
We test its differential on the tangent plane and compute the full
cooriented area vector.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function Filter Topology
open TestSpheres (det)
open WallSwitch (cross)
open scoped ContDiff Manifold

def lat (x : S) := (outward x).1

def profile (A B : ℝ → ℝ) (X : Y) : Y :=
  (A X.1,B X.1*X.2.1,B X.1*X.2.2)

def revolve (A B : ℝ → ℝ) : Map := profile A B ∘ outward

def speed (A B : ℝ → ℝ) (X V : Y) : Y :=
  (deriv A X.1*V.1,
   deriv B X.1*V.1*X.2.1+B X.1*V.2.1,
   deriv B X.1*V.1*X.2.2+B X.1*V.2.2)

def normal (A B : ℝ → ℝ) (X : Y) : Y :=
  (X.1*B X.1 - (1-X.1^2)*deriv B X.1,
    deriv A X.1 * X.2.1, deriv A X.1 * X.2.2)

def dot (X V : Y) := X.1*V.1 + X.2.1*V.2.1 + X.2.2*V.2.2

theorem lat_cont : Continuous lat := outward_regular.1.continuous.fst
theorem lat_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ lat :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contMDiff.comp outward_regular.1

theorem unit_sq (x : S) : TestSpheres.sq (outward x) = 1 := TestSpheres.coordinates_unit x

theorem lat_sq (x : S) : lat x ^ 2 ≤ 1 := by
  have h := unit_sq x
  unfold TestSpheres.sq at h
  unfold lat
  linarith [sq_nonneg (outward x).2.1,sq_nonneg (outward x).2.2]

theorem lat_bounds (x : S) : -1 ≤ lat x ∧ lat x ≤ 1 :=
  abs_le.mp (abs_le_of_sq_le_sq (by linarith [lat_sq x]) zero_le_one)

variable {A B : ℝ → ℝ} {X U V : Y}

theorem profile_smooth (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (profile A B) := by unfold profile; fun_prop

theorem revolve_smooth (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ (revolve A B) :=
  (profile_smooth ha hb).contMDiff.comp outward_regular.1

theorem movie_smooth {A B : ℝ → ℝ → ℝ} (ha : ContDiff ℝ ∞ (uncurry A))
    (hb : ContDiff ℝ ∞ (uncurry B)) : Smooth (fun t => revolve (A t) (B t)) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Y => profile (A z.1) (B z.1) z.2) := by
    have a : ContDiff ℝ ∞ (fun z : ℝ × Y => A z.1 z.2.1) :=
      ha.comp (f := fun z : ℝ × Y => (z.1,z.2.1)) (contDiff_fst.prodMk contDiff_snd.fst)
    have b : ContDiff ℝ ∞ (fun z : ℝ × Y => B z.1 z.2.1) :=
      hb.comp (f := fun z : ℝ × Y => (z.1,z.2.1)) (contDiff_fst.prodMk contDiff_snd.fst)
    exact a.prodMk ((b.mul contDiff_snd.snd.fst).prodMk (b.mul contDiff_snd.snd.snd))
  have ht : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × S → ℝ) := contMDiff_fst
  exact hp.contMDiff.comp (ht.prodMk_space (outward_regular.1.comp contMDiff_snd))

theorem profile_derivative (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) (X V : Y) :
    fderiv ℝ (profile A B) X V = speed A B X V := by
  have h := (hasDerivAt_id' (0 : ℝ)).smul_const V
  rw [one_smul] at h
  have hd := h.const_add X
  have hg := ((profile_smooth ha hb).differentiable (by simp) X).hasFDerivAt
  have hf := hg.comp_hasDerivAt_of_eq 0 hd (by simp)
  have line (x v : ℝ) : HasDerivAt (fun t : ℝ => x+t*v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x
  have hA : HasDerivAt (fun t : ℝ => A (X.1+t*V.1)) (deriv A X.1*V.1) 0 :=
    ((ha.differentiable (by simp) X.1).hasDerivAt.comp_of_eq 0 (line X.1 V.1) (by simp))
  have hB : HasDerivAt (fun t : ℝ => B (X.1+t*V.1)) (deriv B X.1*V.1) 0 :=
    ((hb.differentiable (by simp) X.1).hasDerivAt.comp_of_eq 0 (line X.1 V.1) (by simp))
  have hxy := hA.prodMk ((hB.mul (line X.2.1 V.2.1)).prodMk (hB.mul (line X.2.2 V.2.2)))
  simp only [zero_mul,add_zero] at hxy
  exact hf.unique hxy

theorem speed_kernel (hx : TestSpheres.sq X = 1) (hv : dot X V = 0)
    (hp : 0 < B X.1)
    (hm : deriv A X.1 = 0 → (1-X.1^2)*deriv B X.1 - X.1*B X.1 ≠ 0)
    (he : speed A B X V = 0) : V = 0 := by
  have he₀ : deriv A X.1 * V.1 = 0 := congrArg Prod.fst he
  have he₁ : deriv B X.1*V.1*X.2.1 + B X.1*V.2.1 = 0 :=
    congrArg (fun z : Y => z.2.1) he
  have he₂ : deriv B X.1*V.1*X.2.2 + B X.1*V.2.2 = 0 :=
    congrArg (fun z : Y => z.2.2) he
  have h0 : V.1 = 0 := by
    by_contra hn
    apply hm ((mul_eq_zero.mp he₀).resolve_right hn)
    apply mul_right_cancel₀ hn
    unfold TestSpheres.sq at hx
    unfold dot at hv
    linear_combination X.2.1*he₁ + X.2.2*he₂ - B X.1*hv - deriv B X.1*V.1*hx
  rw [h0,mul_zero,zero_mul,zero_add] at he₁ he₂
  exact Prod.ext h0 (Prod.ext ((mul_eq_zero.mp he₁).resolve_left hp.ne')
    ((mul_eq_zero.mp he₂).resolve_left hp.ne'))

theorem revolve_imm (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hp : ∀ s, 0 < B s)
    (hm : ∀ s, deriv A s = 0 → (1-s^2)*deriv B s - s*B s ≠ 0) :
    Imm (revolve A B) := by
  have hs := revolve_smooth ha hb
  refine ⟨hs,fun x => (inj_iff _ _ (hs x)).mpr ?_⟩
  have hx := (inj_iff _ x (outward_regular.1 x)).mp (outward_regular.2 x)
  have hg := (stereo_deriv outward_regular.1 x).differentiableAt (by simp)
  change Injective (fderiv ℝ (profile A B ∘ outward ∘ param x) (ctr x))
  rw [fderiv_comp _ ((profile_smooth ha hb).differentiable (by simp) _) hg]
  apply (injective_iff_map_eq_zero _).mpr
  intro v he
  let V := fderiv ℝ (outward ∘ param x) (ctr x) v
  have hd : fderiv ℝ (profile A B) (outward x) V = 0 := by
    have hh : fderiv ℝ (profile A B) (outward (param x (ctr x))) V = 0 := he
    rwa [param_center] at hh
  rw [profile_derivative ha hb] at hd
  have hv := Attachments.tangent_radial (param_smooth x) (ctr x) v
  rw [param_center] at hv
  exact hx ((speed_kernel (unit_sq x) hv (hp _) (hm _) hd).trans (map_zero _).symm)

theorem same_latitude (hp : ∀ s, 0 < B s) {x y : S} (hs : lat x = lat y)
    (he : revolve A B x = revolve A B y) : x = y := by
  have hv : B (lat x) • (outward x).2 = B (lat y) • (outward y).2 := congrArg Prod.snd he
  rw [← hs] at hv
  exact outward_inj (Prod.ext hs (smul_right_injective _ (hp _).ne' hv))

end SphereQ.Lobes
