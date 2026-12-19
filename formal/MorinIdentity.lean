import MorinModel

/-! # Agreement of the compact formula with the ruled model -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin

variable {t : ℝ} {p q r X : Y}

theorem nonaxis (h : 0 < radiusSq p) : p ≠ 0 := by
  intro hp
  simp [hp,radiusSq] at h

theorem ruled_x (t : ℝ) (h : 0 < radiusSq p) : (ruled t (cyl p)).1 =
    ((radiusSq p-height p)*p.1)/(radiusSq p*Real.sqrt (radiusSq p)) := by
  have h1 := (Real.sqrt_pos.mpr h).ne'
  simp only [ruled,cyl]
  field_simp

theorem ruled_y (t : ℝ) (h : 0 < radiusSq p) : (ruled t (cyl p)).2.1 =
    ((radiusSq p+height p)*p.2.1)/(radiusSq p*Real.sqrt (radiusSq p)) := by
  have h1 := (Real.sqrt_pos.mpr h).ne'
  simp only [ruled,cyl]
  field_simp

theorem ruled_r (t : ℝ) (h : 0 < radiusSq p) :
    radiusSq (ruled t (cyl p)) = quad p / radiusSq p ^ 2 := by
  change (ruled t (cyl p)).1^2+(ruled t (cyl p)).2.1^2 = _
  rw [ruled_x t h,ruled_y t h,div_pow,div_pow,← add_div,←quad_identity,
    mul_pow,Real.sq_sqrt h.le]
  field_simp

theorem ruled_z (t : ℝ) (h : 0 < radiusSq p) :
    (ruled t (cyl p)).2.2 = (2*p.1*p.2.1+t*radiusSq p)*height p/(radiusSq p)^2 := by
  have h1 := (Real.sqrt_pos.mpr h).ne'
  simp only [ruled,cyl]
  field_simp
  ring_nf
  rw [Real.sq_sqrt h.le]
  ring

theorem ruled_den (t : ℝ) (h : 0 < radiusSq p) :
    1+radiusSq (ruled t (cyl p)) = weight p / (radiusSq p)^2 := by
  rw [ruled_r t h,weight]
  field_simp

theorem ruled_radial (t : ℝ) (h : 0 < radiusSq p) :
    Real.sqrt (1+radiusSq (ruled t (cyl p))) = radial p / radiusSq p := by
  rw [ruled_den t h,Real.sqrt_div (weight_pos (nonaxis h)).le,Real.sqrt_sq h.le]
  rfl

theorem ruled_root (t : ℝ) (h : 0 < radiusSq p) :
    Real.sqrt (Real.sqrt (1+radiusSq (ruled t (cyl p)))) =
      root p / Real.sqrt (radiusSq p) := by
  rw [ruled_radial t h,Real.sqrt_div (radial_pos (nonaxis h)).le]
  rfl

theorem damp_r (t : ℝ) (h : 0 < radiusSq p) :
    radiusSq (damp (ruled t (cyl p))) = quad p / (radiusSq p * radial p) := by
  have h2 := (radial_pos (nonaxis h)).ne'
  rw [damp_radius,ruled_radial t h,ruled_r t h]
  field_simp

theorem damp_x (t : ℝ) (h : 0 < radiusSq p) :
    (damp (ruled t (cyl p))).1 = ((radiusSq p-height p)*p.1)/(radiusSq p*root p) := by
  have h1 := (Real.sqrt_pos.mpr h).ne'
  have h2 := (root_pos (nonaxis h)).ne'
  simp only [damp,ruled_x t h,ruled_root t h]
  field_simp

theorem damp_y (t : ℝ) (h : 0 < radiusSq p) :
    (damp (ruled t (cyl p))).2.1 = ((radiusSq p+height p)*p.2.1)/(radiusSq p*root p) := by
  have h1 := (Real.sqrt_pos.mpr h).ne'
  have h2 := (root_pos (nonaxis h)).ne'
  simp only [damp,ruled_y t h,ruled_root t h]
  field_simp

theorem damp_factor (t : ℝ) (h : 0 < radiusSq p) :
    Real.exp (damp (ruled t (cyl p))).2.2 = factor t p := by
  have h2 := (weight_pos (nonaxis h)).ne'
  simp only [factor,damp,ruled_z t h,ruled_den t h]
  congr 1
  field_simp

theorem halfway_eq (t : ℝ) (h : 0 < radiusSq p) :
    halfway t p = wrap (ruled t (cyl p)) := by
  have h₁ := (root_pos (nonaxis h)).ne'
  have h₂ := (radial_pos (nonaxis h)).ne'
  have h₃ : 0 < radiusSq p * radial p + quad p := denom_pos (nonaxis h)
  have h₄ : root p ^ 2 = radial p := Real.sq_sqrt (radial_pos (nonaxis h)).le
  have h₅ : 1 + quad p / (radiusSq p * radial p) =
      (radiusSq p * radial p + quad p) / (radiusSq p * radial p) := by field_simp
  simp only [halfway,wrap,Function.comp_apply,ray,damp_factor t h,damp_x t h,
    damp_y t h,damp_r t h,denom,h₅]
  ext <;> field_simp <;> rw [h₄]

theorem wrap_misses_poles (X : Y) : wrap X ≠ (0,0,-1) := by
  have h : 0 < length (wrap X) + (wrap X).2.2 := by
    rw [wrap,Function.comp_apply,ray_pos]
    exact div_pos (by positivity) (den_pos _)
  intro he
  rw [he] at h
  norm_num [length,radiusSq] at h

end SphereQ.Morin
end
