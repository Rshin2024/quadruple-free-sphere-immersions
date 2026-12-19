import LobesRound

/-!
# Outward orientation and transversality of the two circular lobes

The cross product is evaluated in arbitrary positively oriented
tangent coordinates on the actual source sphere.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Function Topology
open TestSpheres (det)
open scoped ContDiff

variable (R : Round) {s c : ℝ} {x y : S} {U V : Y}

theorem local_normal (hx : R.m < |lat x|)
    (he : ∀ᶠ s in 𝓝 (lat x), (1-s^2)*R.B s^2 = 1-(R.X s-c)^2) :
    ∃ r > (0:ℝ), normal R.X R.B (outward x) = r • (R.surface x - (c,0,0)) := by
  let s := lat x
  have hp := R.X_positive_derivative hx
  have hb := R.B_positive s
  have hd := (radial_speed (R.B_smooth.contDiffAt (x := s))).deriv
  have hq := ((((R.X_smooth.differentiable (by simp) s).hasDerivAt.sub_const c).pow 2).const_sub 1).deriv
  change deriv (fun u => 1-(R.X u-c)^2) s = _ at hq
  have hl : (fun u => (1-u^2)*R.B u^2) =ᶠ[𝓝 s] fun u => 1-(R.X u-c)^2 := he
  rw [hl.deriv_eq,hq] at hd
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
  refine ⟨deriv R.X s / R.B s,div_pos hp hb,?_⟩
  change (s*R.B s - (1-s^2)*deriv R.B s,deriv R.X s*(outward x).2.1,
    deriv R.X s*(outward x).2.2) = (deriv R.X s / R.B s) •
      ((R.X s,R.B s*(outward x).2.1,R.B s*(outward x).2.2) - (c,0,0) : Y)
  simp only [Prod.smul_mk,Prod.mk_sub_mk,smul_eq_mul,sub_zero,
    Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · unfold slope at hd
    field_simp
    linarith only [hd]
  · field_simp
  · field_simp

theorem positive_side (hs : R.m+R.d < lat x) :
    ∃ r > (0:ℝ), normal R.X R.B (outward x) = r • (R.surface x - (R.c,0,0)) := by
  apply R.local_normal (by linarith [R.width,le_abs_self (lat x)])
  filter_upwards [eventually_gt_nhds hs] with s h
  exact R.cap_right h.le

theorem negative_side (hs : lat x < -(R.m+R.d)) :
    ∃ r > (0:ℝ), normal R.X R.B (outward x) = r • (R.surface x - (-R.c,0,0)) := by
  apply R.local_normal (by linarith [R.width,neg_le_abs (lat x)])
  filter_upwards [eventually_lt_nhds hs] with s h
  simpa only [sub_neg_eq_add] using R.cap_left h.le

theorem oriented (hu : dot (outward x) U = 0) (hv : dot (outward x) V = 0)
    (hi : 0 < det (outward x) U V) (hs : R.m+R.d < |lat x|) :
    let Df := fderiv ℝ (profile R.X R.B) (outward x)
    let c := if 0 < lat x then R.c else -R.c
    ∃ r > (0:ℝ), WallSwitch.cross (Df U) (Df V) = r • (R.surface x - (c,0,0)) := by
  dsimp only
  have hdir : ∃ r > (0:ℝ), normal R.X R.B (outward x) =
      r • (R.surface x - ((if 0 < lat x then R.c else -R.c),0,0)) := by
    rcases lt_abs.mp hs with h|h
    · rw [if_pos (by linarith [R.turning,R.width] : 0 < lat x)]
      exact R.positive_side h
    rw [if_neg (by linarith [R.turning,R.width] : ¬0 < lat x)]
    exact R.negative_side (by linarith)
  obtain ⟨r,hr,he⟩ := hdir
  rw [profile_derivative R.X_smooth R.B_smooth,profile_derivative R.X_smooth R.B_smooth,
    image_cross _ _ (unit_sq x) hu hv,he,smul_smul]
  exact ⟨_,mul_pos (mul_pos (R.B_positive _) hi) hr,rfl⟩

private theorem independent {c : ℝ} {Z : Y} (hc : 0 < c) (hz : Z.1 = 0)
    (hr : 0 < Z.2.1^2+Z.2.2^2) (u v : ℝ)
    (h : u • (Z-(c,0,0)) + v • (Z-(-c,0,0)) = 0) : u = 0 ∧ v = 0 := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sub,Prod.fst_zero,smul_eq_mul,hz] at h0
  have he : u = v := by
    apply mul_left_cancel₀ hc.ne'
    linarith
  have hne : Z.2 ≠ 0 := by intro e; simp [e] at hr
  change u • (Z.2 - 0) + v • (Z.2 - 0) = 0 at h1
  rw [sub_zero,← add_smul] at h1
  have hh := (smul_eq_zero.mp h1).resolve_right hne
  constructor <;> linarith

private theorem ordered_transverse (hx : R.m+R.d < lat x) (hy : lat y < -(R.m+R.d))
    (he : R.surface x = R.surface y) (hne : x ≠ y) (u v : ℝ)
    (h : u • normal R.X R.B (outward x) + v • normal R.X R.B (outward y) = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨a,ha,ha'⟩ := R.positive_side hx
  obtain ⟨b,hb,hb'⟩ := R.negative_side hy
  have hh : R.surface x ∈ R.doubleRing := R.one_circle ▸
    (show R.surface x ∈ doubles R.surface from ⟨x,y,hne,rfl,he.symm⟩)
  rw [ha',hb',← he,smul_smul,smul_smul] at h
  obtain ⟨h1,h2⟩ := independent R.center hh.1 (by rw [hh.2]; nlinarith [R.center,R.overlap]) _ _ h
  exact ⟨(mul_eq_zero.mp h1).resolve_right ha.ne',(mul_eq_zero.mp h2).resolve_right hb.ne'⟩

theorem transverse (hne : x ≠ y) (he : R.surface x = R.surface y) (u v : ℝ)
    (h : u • normal R.X R.B (outward x) + v • normal R.X R.B (outward y) = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨hh,hs⟩ := R.two_heights hne he
  have hz := R.crossing_bounds.1
  rw [← R.crossing_lat hs] at hz
  rcases lt_abs.mp hz with hp|hn
  · exact R.ordered_transverse hp (by linarith) he hne u v h
  rw [add_comm] at h
  exact (R.ordered_transverse (x := y) (y := x) (by linarith) (by linarith)
    he.symm hne.symm v u h).symm

end SphereQ.Lobes.Round
