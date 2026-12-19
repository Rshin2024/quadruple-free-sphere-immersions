import SleeveRank
import Mathlib.Tactic.Module

/-!
# Coordinate columns and positive triangular changes
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


open WallSwitch (vec)
open MarkedDisks (normSq)
open Orthogonalize (mix mix_pos)
variable {a u v w x y : V} {M : Full} {s : ℝ}

def axis0 : Section := (1,0)
def axis1 : Section := (0,vec (1,0))
def axis2 : Section := (0,vec (0,1))

def col (M : Full) (z : Section) := vector (M z)

theorem length (Y : Y) : ⟪vector Y,vector Y⟫ = normSq Y := by
  rw [Orthogonalize.dot]
  change Y.1*Y.1+Y.2.1*Y.2.1+Y.2.2*Y.2.2 = _
  simp only [normSq,sq]

def form (a u v : V) : Full :=
  coordinates.comp (((ContinuousLinearMap.fst ℝ ℝ P).smulRight a) +
    (((EuclideanSpace.proj (0:Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ P)).smulRight u) +
    (((EuclideanSpace.proj (1:Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ P)).smulRight v))

theorem form_apply (a u v : V) (z : Section) :
    form a u v z = coordinates (z.1 • a + z.2 0 • u + z.2 1 • v) := rfl

theorem form_smooth {a u v : ℝ → V} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun t => form (a t) (u t) (v t)) := by
  unfold form
  exact contDiff_const.clm_comp
    (((contDiff_const.smulRight ha).add (contDiff_const.smulRight hu)).add
      (contDiff_const.smulRight hv))

theorem expand (M : Full) (z : Section) :
    vector (M z) = z.1 • col M axis0 + z.2 0 • col M axis1 + z.2 1 • col M axis2 := by
  have h : z = z.1 • axis0 + z.2 0 • axis1 + z.2 1 • axis2 := by
    apply Prod.ext
    · simp [axis0,axis1,axis2]
    ext i
    fin_cases i <;> simp [axis0,axis1,axis2]
  unfold col
  rw [← map_smul vector,← map_smul vector,← map_smul vector,← map_add,← map_add,
    ← map_smul M,← map_smul M,← map_smul M,← map_add,← map_add]
  exact congrArg (fun X => vector (M X)) h

theorem reconstruct (M : Full) : form (col M axis0) (col M axis1) (col M axis2) = M := by
  apply ContinuousLinearMap.ext
  intro z
  rw [form_apply,← expand,coord_vec]

def Independent (a u v : V) : Prop :=
  ∀ r s t : ℝ, r • a + s • u + t • v = 0 → r = 0 ∧ s = 0 ∧ t = 0

theorem independent (hi : Injective M) :
    Independent (col M axis0) (col M axis1) (col M axis2) := by
  intro r s t h
  have he : (r,vec (s,t)) = (0:Section) := by
    apply hi
    apply vec_inj
    rw [expand,map_zero,map_zero]
    exact h
  exact ⟨congrArg Prod.fst he,congrArg (fun z : Section => z.2 0) he,
    congrArg (fun z : Section => z.2 1) he⟩

theorem form_inj (h : Independent a u v) : Injective (form a u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z he
  rw [form_apply] at he
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ (coords_inj (he.trans (map_zero _).symm))
  refine Prod.ext h₁ ?_
  ext i
  fin_cases i
  · exact h₂
  · exact h₃

structure Upper (a u v x y : V) : Prop where
  first : ∃ m > (0:ℝ), ∃ r : ℝ, x = r • a + m • u
  second : ∃ n > (0:ℝ), ∃ p q : ℝ, y = p • a + q • u + n • v

theorem Upper.independent (h : Upper a u v x y) (hi : Independent a u v) :
    Independent a x y := by
  obtain ⟨m,hm,r,rfl⟩ := h.first
  obtain ⟨n,hn,p,q,rfl⟩ := h.second
  intro b c d he
  have h' : (b+c*r+d*p) • a + (c*m+d*q) • u + (d*n) • v = 0 := by
    rw [← he]
    module
  obtain ⟨h₁,h₂,h₃⟩ := hi _ _ _ h'
  have hd := (mul_eq_zero.mp h₃).resolve_right hn.ne'
  rw [hd,zero_mul,add_zero] at h₂
  have hc := (mul_eq_zero.mp h₂).resolve_right hm.ne'
  exact ⟨by simpa [hc,hd] using h₁,hc,hd⟩

theorem Upper.mix (h : Upper a u v x y) (hs : s ∈ I) :
    Upper a u v (mix s u x) (mix s v y) := by
  obtain ⟨m,hm,r,rfl⟩ := h.first
  obtain ⟨n,hn,p,q,rfl⟩ := h.second
  constructor
  · exact ⟨_,mix_pos hs zero_lt_one hm,s*r,by unfold Orthogonalize.mix;module⟩
  · exact ⟨_,mix_pos hs zero_lt_one hn,s*p,s*q,by unfold Orthogonalize.mix;module⟩

theorem form_mix (s : ℝ) (a u v x y : V) :
    (1-s) • form a u v + s • form a x y = form a (mix s u x) (mix s v y) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [add_apply,smul_apply,smul_apply,form_apply,form_apply,form_apply,
    ← map_smul coordinates,← map_smul coordinates,← map_add]
  congr 1
  unfold mix
  module

theorem upper_rank (hi : Injective M)
    (h : Upper (col M axis0) (col M axis1) (col M axis2) x y) (hs : s ∈ I) :
    Injective ((1-s) • M + s • form (col M axis0) x y) := by
  have hh := form_inj ((h.mix hs).independent (independent hi))
  rw [← form_mix,reconstruct] at hh
  exact hh

end SphereQ.Sleeves
end
