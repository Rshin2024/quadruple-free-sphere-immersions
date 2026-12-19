import LobesRevolve

/-!
# An explicit family of two-lobed spheres

The meridian at latitude s is
(s(s²−a), (s²+1/2)√(1−s²)). For 0 < a < 1/2 the two points
over its crossing have latitudes ±√a. Increasing a past 1 separates
the two half-meridians without a fourfold point. A cubic equation for
the latitude controls all fibres, including tangencies.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Function Topology
open scoped ContDiff Manifold

def axial (a s : ℝ) := s * (s^2-a)
def gain (s : ℝ) := s^2 + 1/2
def lobe (a : ℝ) := revolve (axial a) gain
def j := lobe (1/4)
def splitMap := lobe (5/4)
def radiusSq (s : ℝ) := (s^2 + 1/2)^2 * (1-s^2)
def circle (a : ℝ) := {Z : Y | Z.1 = 0 ∧ Z.2.1^2 + Z.2.2^2 = (a+1/2)^2 * (1-a)}
def doubles (f : Map) := {Z | ∃ x y, x ≠ y ∧ f x = Z ∧ f y = Z}

theorem axial_smooth (a : ℝ) : ContDiff ℝ ∞ (axial a) := by unfold axial; fun_prop
theorem gain_smooth : ContDiff ℝ ∞ gain := by unfold gain; fun_prop
theorem gain_pos (s : ℝ) : 0 < gain s := by unfold gain; positivity

theorem axial_deriv (a s : ℝ) : deriv (axial a) s = 3*s^2 - a := by
  have h := ((hasDerivAt_id' s).mul (((hasDerivAt_id' s).pow 2).sub_const a)).deriv
  change deriv (axial a) s = _ at h
  rw [h]
  simp
  ring

theorem gain_deriv (s : ℝ) : deriv gain s = 2*s := by
  have h := (((hasDerivAt_id' s).pow 2).add_const ((1:ℝ)/2)).deriv
  change deriv gain s = _ at h
  simpa using h

variable {a s t w : ℝ} {x y : S} {Z : Y}

theorem lobe_imm (ha : 0 < a) (hu : a < 3/2) : Imm (lobe a) := by
  apply revolve_imm (axial_smooth a) gain_smooth gain_pos
  intro s he
  rw [axial_deriv] at he
  rw [gain_deriv,gain,show (1-s^2)*(2*s)-s*(s^2+1/2) = s*(3/2-3*s^2) by ring]
  exact mul_ne_zero (by intro h; rw [h] at he; linarith) (by linarith)

theorem first_eq (a : ℝ) (x : S) : (lobe a x).1 = axial a (lat x) := rfl

theorem radial_eq (a : ℝ) (x : S) :
    (lobe a x).2.1^2 + (lobe a x).2.2^2 = radiusSq (lat x) := by
  have hs := unit_sq x
  simp only [lobe,revolve,Function.comp_apply,profile,gain,radiusSq,lat]
  unfold TestSpheres.sq at hs
  linear_combination ((outward x).1^2 + 1/2)^2 * hs

theorem same_axial (h : axial a s = axial a t) (hne : s ≠ t) :
    s^2+s*t+t^2 = a := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold axial at h
  linear_combination h

theorem cubic_three (h1 : axial a s = axial a t) (h2 : axial a s = axial a w)
    (hs : s ≠ t) (ht : s ≠ w) (hw : t ≠ w) : s+t+w = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
  linear_combination same_axial h1 hs - same_axial h2 ht

theorem lobe_free (a : ℝ) : Free (lobe a) := by
  rintro Z p ⟨hp,he⟩
  have hi : Injective (lat ∘ p) := by
    intro i k h
    exact hp (same_latitude gain_pos h ((he i).trans (he k).symm))
  have hx (k : Fin 4) : axial a (lat (p 0)) = axial a (lat (p k)) :=
    congrArg Prod.fst ((he 0).trans (he k).symm)
  have h1 := cubic_three (hx 1) (hx 2) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  have h2 := cubic_three (hx 1) (hx 3) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  exact hi.ne (show (2:Fin 4) ≠ 3 by decide) (show lat (p 2) = lat (p 3) by linarith)

theorem lobe_good (ha : 0 < a) (hu : a < 3/2) : Good univ (lobe a) :=
  ⟨lobe_imm ha hu,lobe_free _,fun _ => mem_univ _⟩

theorem double_latitudes (ha : 0 < a) (hu : a < 1/2) (hne : x ≠ y)
    (he : lobe a x = lobe a y) : lat x = -lat y ∧ lat x ^ 2 = a := by
  have hd : lat x ≠ lat y := fun h => hne (same_latitude gain_pos h he)
  have hf : axial a (lat x) = axial a (lat y) := congrArg Prod.fst he
  have hq := same_axial hf hd
  have hr : radiusSq (lat x) = radiusSq (lat y) := by rw [← radial_eq a x,← radial_eq a y,he]
  have hlt : (lat x)^4+(lat x)^2*(lat y)^2+(lat y)^4 < 3/4 := by
    have hh : (lat x)^2-lat x*lat y+(lat y)^2 ≤ 3*a := by
      nlinarith [sq_nonneg (lat x+lat y)]
    calc
      _ = a*((lat x)^2-lat x*lat y+(lat y)^2) := by rw [← hq]; ring
      _ ≤ a*(3*a) := mul_le_mul_of_nonneg_left hh ha.le
      _ < 3/4 := by nlinarith
  have eq : (lat x ^ 2 - lat y ^ 2) *
      (3/4-((lat x)^4+(lat x)^2*(lat y)^2+(lat y)^4)) = 0 := by
    unfold radiusSq at hr
    linear_combination hr
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr hlt).ne')
  have hxy := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left hd
  exact ⟨hxy,by rw [hxy] at hq ⊢; linarith⟩

theorem double_circle_subset (ha : 0 < a) (hu : a < 1/2) : doubles (lobe a) ⊆ circle a := by
  rintro _ ⟨x,y,hne,rfl,he⟩
  have h := (double_latitudes ha hu hne he.symm).2
  exact ⟨by rw [first_eq,axial,h,sub_self,mul_zero],by rw [radial_eq,radiusSq,h]⟩

theorem circle_preimage (ha : 0 < a) (hz : Z ∈ circle a) (hs : s^2 = a) :
    ∃ x : S, lat x = s ∧ lobe a x = Z := by
  let C : Y := (s,Z.2.1/(a+1/2),Z.2.2/(a+1/2))
  have hn : TestSpheres.sq C = 1 := by
    simp only [C,TestSpheres.sq,hs,div_pow]
    rw [add_assoc,← add_div,hz.2,mul_div_cancel_left₀ _ (by positivity)]
    ring
  have hv : ‖vector C‖ = 1 := by
    have he := TestSpheres.coordinates_sq (vector C)
    rw [coord_vec,hn] at he
    nlinarith [norm_nonneg (vector C)]
  let x : S := ⟨vector C,mem_sphere_zero_iff_norm.mpr hv⟩
  have hX : outward x = C := coord_vec C
  refine ⟨x,congrArg Prod.fst hX,?_⟩
  rw [lobe,revolve,comp_apply,hX]
  simp only [profile,C,axial,gain,hs,sub_self,mul_zero]
  have hp : a+1/2 ≠ 0 := by positivity
  exact Prod.ext hz.1.symm (Prod.ext (mul_div_cancel₀ _ hp) (mul_div_cancel₀ _ hp))

theorem double_circle (ha : 0 < a) (hu : a < 1/2) : doubles (lobe a) = circle a := by
  refine Set.Subset.antisymm (double_circle_subset ha hu) ?_
  intro Z hZ
  obtain ⟨x,hx,hf⟩ := circle_preimage ha hZ (Real.sq_sqrt ha.le)
  obtain ⟨y,hy,hg⟩ := circle_preimage (s := -Real.sqrt a) ha hZ (by rw [neg_sq,Real.sq_sqrt ha.le])
  refine ⟨x,y,?_,hf,hg⟩
  intro he
  rw [he,hy] at hx
  linarith [Real.sqrt_pos.mpr ha]

theorem no_triple (ha : 0 < a) (hu : a < 1/2) (hne : x ≠ y) (he : lobe a x = lobe a y)
    {v : S} (hv : lobe a x = lobe a v) : v = x ∨ v = y := by
  by_cases h : x = v
  · exact .inl h.symm
  have h₁ := (double_latitudes ha hu hne he).1
  have h₂ := (double_latitudes ha hu h hv).1
  exact .inr (same_latitude gain_pos (by linarith) (hv.symm.trans he))

end SphereQ.Lobes
