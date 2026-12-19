import SleeveColumns
import SleeveExtend

/-!
# Orthogonalization relative to the fixed first column

The two projection and normalization steps are smooth on a compact
family of independent triples. Already orthonormal triples are fixed
exactly. Every straight mixture with the input frame stays independent.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


open WallSwitch (vec)
open Orthogonalize (normalize_unit)
open MarkedDisks (normSq plane_norm)
variable {a u v x y : V} {d : Y} {T : Port}

structure UnitFrame (a u v : V) : Prop where
  aa : ⟪a,a⟫ = 1
  uu : ⟪u,u⟫ = 1
  vv : ⟪v,v⟫ = 1
  au : ⟪a,u⟫ = 0
  av : ⟪a,v⟫ = 0
  uv : ⟪u,v⟫ = 0

theorem UnitFrame.length (h : UnitFrame a u v) (z : Section) :
    normSq (form a u v z) = z.1^2 + ‖z.2‖^2 := by
  have hua : ⟪u,a⟫ = 0 := by rw [real_inner_comm,h.au]
  have hva : ⟪v,a⟫ = 0 := by rw [real_inner_comm,h.av]
  have hvu : ⟪v,u⟫ = 0 := by rw [real_inner_comm,h.uv]
  rw [← SphereQ.Sleeves.length,form_apply,vec_coord,plane_norm]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    h.aa,h.uu,h.vv,h.au,h.av,h.uv,hua,hva,hvu]
  ring

theorem Euclidean.unit_frame (h : Euclidean d T) :
    UnitFrame (col T.toContinuousLinearMap axis0) (col T.toContinuousLinearMap axis1)
      (col T.toContinuousLinearMap axis2) := by
  let c := col T.toContinuousLinearMap
  have hl (z : Section) : ⟪c z,c z⟫ = z.1^2 + ‖z.2‖^2 := (SphereQ.Sleeves.length (T z)).trans (h.length z)
  have h1 : ⟪c axis0,c axis0⟫ = 1 := by rw [hl];simp [axis0]
  have h2 : ⟪c axis1,c axis1⟫ = 1 := by rw [hl,plane_norm];simp [axis1]
  have h3 : ⟪c axis2,c axis2⟫ = 1 := by rw [hl,plane_norm];simp [axis2]
  have orth (r s : Section) (hr : ⟪c r,c r⟫ = 1) (hs : ⟪c s,c s⟫ = 1)
      (hu : (r+s).1^2 + ‖(r+s).2‖^2 = 2) : ⟪c r,c s⟫ = 0 := by
    have hh : c (r+s) = c r + c s := by simp [c,col]
    have hnd := (hl (r+s)).trans hu
    rw [hh,inner_add_left,inner_add_right,inner_add_right,hr,hs,real_inner_comm (c r) (c s)] at hnd
    linarith
  refine ⟨h1,h2,h3,orth _ _ h1 h2 ?_,orth _ _ h1 h3 ?_,orth _ _ h2 h3 ?_⟩ <;>
    rw [plane_norm] <;> norm_num [axis0,axis1,axis2]

def residual (a u : V) := u - ⟪a,u⟫ • a
def first (a u : V) := Orthogonalize.normalize (residual a u)
def residual₂ (a u v : V) := v - ⟪a,v⟫ • a - ⟪first a u,v⟫ • first a u
def second (a u v : V) := Orthogonalize.normalize (residual₂ a u v)

theorem Independent.first_ne (h : Independent a u v) : residual a u ≠ 0 := by
  intro he
  have hh : (-⟪a,u⟫) • a + (1:ℝ) • u + (0:ℝ) • v = 0 := by
    rw [← he]
    unfold residual
    module
  exact one_ne_zero (h _ _ _ hh).2.1

theorem Independent.first_coeff (h : Independent a u v) :
    ∃ m > (0:ℝ), ∃ r : ℝ, first a u = r • a + m • u := by
  refine ⟨_,inv_pos.mpr (norm_pos_iff.mpr h.first_ne),-‖residual a u‖⁻¹ * ⟪a,u⟫,?_⟩
  unfold first Orthogonalize.normalize residual
  module

theorem Independent.second_ne (h : Independent a u v) : residual₂ a u v ≠ 0 := by
  intro he
  obtain ⟨m,_,r,heq⟩ := h.first_coeff
  have hh : (-⟪a,v⟫-⟪first a u,v⟫*r) • a + (-⟪first a u,v⟫*m) • u + (1:ℝ) • v = 0 := by
    rw [← he]
    unfold residual₂
    rw [heq]
    module
  exact one_ne_zero (h _ _ _ hh).2.2

theorem Independent.upper (h : Independent a u v) :
    Upper a u v (first a u) (second a u v) := by
  obtain ⟨m,_,r,heq⟩ := h.first_coeff
  let n := ‖residual₂ a u v‖⁻¹
  refine ⟨h.first_coeff,n,inv_pos.mpr (norm_pos_iff.mpr h.second_ne),
    n*(-⟪a,v⟫-⟪first a u,v⟫*r),n*(-⟪first a u,v⟫*m),?_⟩
  change n • (v - ⟪a,v⟫ • a - ⟪first a u,v⟫ • first a u) = _
  rw [heq]
  module

theorem Independent.frame (h : Independent a u v) (ha : ⟪a,a⟫ = 1) :
    UnitFrame a (first a u) (second a u v) := by
  have h1 : ⟪first a u,first a u⟫ = 1 := normalize_unit h.first_ne
  have h2 : ⟪second a u v,second a u v⟫ = 1 := normalize_unit h.second_ne
  have ha1 : ⟪a,first a u⟫ = 0 := by
    unfold first Orthogonalize.normalize
    rw [inner_smul_right,residual,inner_sub_right,inner_smul_right,ha,mul_one,sub_self,mul_zero]
  have h1a : ⟪first a u,a⟫ = 0 := by rw [real_inner_comm,ha1]
  refine ⟨ha,h1,h2,ha1,?_,?_⟩
  · unfold second Orthogonalize.normalize
    simp only [inner_smul_right,residual₂,inner_sub_right,ha,ha1,mul_zero,mul_one,sub_self]
  · unfold second Orthogonalize.normalize
    simp only [inner_smul_right,residual₂,inner_sub_right,h1a,h1,mul_zero,mul_one,sub_zero,sub_self]

theorem normalize_fix (h : ⟪u,u⟫ = 1) : Orthogonalize.normalize u = u := by
  rw [real_inner_self_eq_norm_sq] at h
  have h1 := (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (h.trans (one_pow 2).symm)
  simp [Orthogonalize.normalize,h1]

theorem UnitFrame.fixed (h : UnitFrame a u v) :
    first a u = u ∧ second a u v = v := by
  have h1 : first a u = u := by simp [first,residual,h.au,normalize_fix h.uu]
  exact ⟨h1,by simp [second,residual₂,h1,h.av,h.uv,normalize_fix h.vv]⟩

theorem orthogonal_fields {a u v : ℝ → V} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hi : ∀ t ∈ I, Independent (a t) (u t) (v t)) :
    ∃ x y : ℝ → V, ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ∀ t ∈ I,
      x t = first (a t) (u t) ∧ y t = second (a t) (u t) (v t) := by
  have h : ContDiff ℝ ∞ (fun t => residual (a t) (u t)) := hu.sub ((ha.inner ℝ hu).smul ha)
  obtain ⟨x,hx,he⟩ := smooth_normalize h (fun t ht => (hi t ht).first_ne)
  have h2 : ContDiff ℝ ∞ (fun t => v t - ⟪a t,v t⟫ • a t - ⟪x t,v t⟫ • x t) :=
    (hv.sub ((ha.inner ℝ hv).smul ha)).sub ((hx.inner ℝ hv).smul hx)
  have heq (t : ℝ) (ht : t ∈ I) : x t = first (a t) (u t) := he t ht
  obtain ⟨y,hy,hf⟩ := smooth_normalize h2 (fun t ht => by
    rw [heq _ ht]
    exact (hi t ht).second_ne)
  exact ⟨x,y,hx,hy,fun t ht => ⟨heq t ht,by rw [hf t ht,heq t ht]; rfl⟩⟩

end SphereQ.Sleeves
end
