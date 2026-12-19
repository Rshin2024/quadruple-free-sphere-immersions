import LobesShape

/-!
# The two exact cap equations and the intersection circle
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Function Filter Topology
open scoped ContDiff

variable (R : Round) {s : ℝ} {x y : S} {Z : Y}

theorem zero_height : R.height 0 = R.b :=
  R.height_flat (by rw [abs_zero]; linarith [R.narrow,R.turning])

theorem poles :
    R.meridian (-1) = (-(1+R.c),0) ∧ R.meridian 1 = (1+R.c,0) := by
  simp [meridian,R.X_odd,height]

theorem bridge (hs : |s| ≤ R.m-R.d) : R.meridian s = (R.X s,R.b) :=
  Prod.ext rfl (R.height_flat hs)

theorem cap_right (hs : R.m+R.d ≤ s) :
    (1-s^2)*R.B s^2 = 1-(R.X s-R.c)^2 := by
  have hp : 0 ≤ s := by linarith [R.turning,R.width]
  rw [B,abs_of_nonneg hp,R.half_arc hs]
  exact R.arc_circle hp

theorem cap_left (hs : s ≤ -(R.m+R.d)) :
    (1-s^2)*R.B s^2 = 1-(R.X s+R.c)^2 := by
  have h := R.cap_right (s := -s) (by linarith)
  rw [R.X_odd,neg_sq,R.B_even] at h
  linarith

theorem right_sphere (hs : R.m+R.d ≤ lat x) :
    TestSpheres.sq (R.surface x - (R.c,0,0)) = 1 := by
  simp only [TestSpheres.sq,Prod.fst_sub,Prod.snd_sub,sub_zero,add_assoc,
    R.first_coord,R.radial_coord,R.height_sq (lat_sq x),R.cap_right hs]
  ring

theorem left_sphere (hs : lat x ≤ -(R.m+R.d)) :
    TestSpheres.sq (R.surface x - (-R.c,0,0)) = 1 := by
  simp only [TestSpheres.sq,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_neg_eq_add,add_assoc,
    R.first_coord,R.radial_coord,R.height_sq (lat_sq x),R.cap_left hs]
  ring

theorem crossing_bounds : R.m+R.d < R.crossing ∧ R.crossing < 1 := by
  have hm := R.turning
  have hd := R.width
  constructor
  · apply (Real.lt_sqrt (show 0 ≤ R.m + R.d by positivity)).mpr
    unfold A
    nlinarith [R.narrow]
  exact (Real.sqrt_lt' one_pos).mpr (by linarith [R.A_small])

theorem crossing_lat (hs : s^2 = R.A) : |s| = R.crossing := by
  rw [crossing,← hs,Real.sqrt_sq_eq_abs]

theorem crossing_dir (hs : s^2 = R.A) : R.X s = 0 := by
  rw [X,axial,hs,sub_self,mul_zero,mul_zero]

theorem crossing_radius (hs : s^2 = R.A) : (1-s^2)*R.B s^2 = 1-R.c^2 := by
  have hm : R.m+R.d < |s| := by rw [R.crossing_lat hs]; exact R.crossing_bounds.1
  rcases lt_abs.mp hm with h|h
  · rw [R.cap_right h.le,R.crossing_dir hs,zero_sub,neg_sq]
  rw [R.cap_left (by linarith),R.crossing_dir hs,zero_add]

theorem at_crossing : R.meridian R.crossing = (0,Real.sqrt (1-R.c^2)) := by
  have hs : R.crossing^2 = R.A := Real.sq_sqrt R.A_pos.le
  apply Prod.ext
  · exact R.crossing_dir hs
  change R.height R.crossing = _
  rw [← R.crossing_radius hs,← R.height_sq (by rw [hs]; linarith [R.A_small]),
    Real.sqrt_sq (R.height_nonneg _)]

theorem bridge_below : R.b < Real.sqrt (1-R.c^2) := by
  have hh := R.low
  have hp : 0 < 2*R.k*R.m^3 := by have := R.positive; have := R.turning; positivity
  have hl : R.b^2 < 1-R.c^2 := by nlinarith [R.center]
  exact (Real.lt_sqrt R.stem.le).mpr hl

theorem crossing_lift (hz : Z ∈ R.doubleRing) (hs : s^2 = R.A) :
    ∃ x : S, lat x = s ∧ R.surface x = Z := by
  let Q : Y := (s,Z.2.1/R.B s,Z.2.2/R.B s)
  have hs' : TestSpheres.sq Q = 1 := by
    simp only [TestSpheres.sq,Q,div_pow]
    rw [add_assoc,← add_div,hz.2,← R.crossing_radius hs,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (R.B_positive s).ne')]
    ring
  have hv : ‖vector Q‖ = 1 := by
    have he := TestSpheres.coordinates_sq (vector Q)
    rw [coord_vec,hs'] at he
    nlinarith [norm_nonneg (vector Q)]
  let x : S := ⟨vector Q,mem_sphere_zero_iff_norm.mpr hv⟩
  have hX : outward x = Q := coord_vec Q
  refine ⟨x,congrArg Prod.fst hX,?_⟩
  rw [surface,revolve,comp_apply,hX]
  simp only [profile,Q,R.crossing_dir hs]
  exact Prod.ext hz.1.symm (Prod.ext (mul_div_cancel₀ _ (R.B_positive s).ne')
    (mul_div_cancel₀ _ (R.B_positive s).ne'))

theorem one_circle : doubles R.surface = R.doubleRing := by
  ext Z
  constructor
  · rintro ⟨x,y,hne,rfl,he⟩
    have h := (R.two_heights hne he.symm).2
    exact ⟨(R.crossing_dir h),by rw [R.radial_coord,R.height_sq (lat_sq x),R.crossing_radius h]⟩
  intro h
  obtain ⟨x,hx,hf⟩ := R.crossing_lift h (Real.sq_sqrt R.A_pos.le)
  obtain ⟨y,hy,hg⟩ := R.crossing_lift (s := -Real.sqrt R.A) h (by rw [neg_sq,Real.sq_sqrt R.A_pos.le])
  refine ⟨x,y,?_,hf,hg⟩
  intro he
  rw [he,hy] at hx
  linarith [Real.sqrt_pos.mpr R.A_pos]

theorem no_third (hne : x ≠ y) (he : R.surface x = R.surface y)
    {v : S} (hv : R.surface x = R.surface v) : v = x ∨ v = y := by
  by_cases h : x = v
  · exact .inl h.symm
  have h₁ := (R.two_heights hne he).1
  have h₂ := (R.two_heights h hv).1
  exact .inr (same_latitude R.B_positive (by linarith) (hv.symm.trans he))

end SphereQ.Lobes.Round
