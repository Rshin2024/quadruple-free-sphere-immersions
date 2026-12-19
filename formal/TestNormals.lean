import TestTriples
import TestSource

/-!
# Spatial and space-time normal calculations

The derivatives are computed from the residuals of the actual moving
spheres. Four trace equations with fixed v have zero common tangent for
every nonzero horizontal crossing speed. For a pair, non-tangency at one
triple excludes tangency anywhere else on the double locus.
-/

noncomputable section
namespace TestSpheres
open Filter Topology

variable {T : Three} {I : Four} {p : Param} {X Y W : Pt} {a b c d r : ℝ}

theorem residual_line (p : Param) (X W : Pt) (d z t : ℝ) :
    residual (p.1 + t*d,p.2) (X+t • W) z =
      residual p X z + t * (2 * dot (X - center z) W - d) + t^2 * sq W := by
  simp only [residual,sq,dot,center,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem residual_derivative (p : Param) (X W : Pt) (d z : ℝ) :
    HasDerivAt (fun t : ℝ => residual (p.1 + t*d,p.2) (X+t • W) z)
      (2 * dot (X - center z) W - d) 0 := by
  simp_rw [residual_line]
  convert (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * dot (X - center z) W - d)).const_add
    (residual p X z)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (sq W)) using 1 <;>
    first | rfl | ring

theorem outward_normal (h : 0 < radiusSq p a) (he : residual p X a = 0) :
    0 < 2 * dot (X - center a) (X - center a) := by
  rw [residual_distance,sub_eq_zero] at he
  have hd : dot (X - center a) (X - center a) = sq (X - center a) := by
    unfold dot sq; ring
  rw [hd,he]
  positivity

/-- The full trace Jacobian has trivial kernel. The residual equations
of this kernel are themselves a four-point cubic interpolation problem. -/
theorem trace_kernel (hI : Function.Injective I)
    (he : ∀ k, 2 * dot (X - center (I k)) W - d = 0) : W = 0 ∧ d = 0 := by
  let q : Param := (sq W - 2 * dot X W + d,0)
  have hq : quadruple I q W := by
    intro k
    rw [← he k]
    simp only [q,residual,dot,center,Prod.fst_sub,Prod.snd_sub]
    ring
  obtain ⟨hw,hu⟩ := (quadruple_iff hI q W).mp hq
  have hw' : W = 0 := by simpa [q] using hw
  exact ⟨hw',by simpa [q,hw',disc,dot,sq] using hu⟩

theorem loop_trace_derivative (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5)
    (X W : Pt) (c w : ℝ) :
    HasDerivAt (fun t : ℝ => residual (loop r (eventTime r s i + t*c)) (X+t • W) w)
      (2 * dot (X - center w) W - c * velocity s) 0 := by
  apply (residual_derivative (crossing r s i) X W (c * velocity s) w).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => eventTime r s i + t*c) (𝓝 0) (𝓝 (eventTime r s i)) := by
    have hc : Continuous (fun t : ℝ => eventTime r s i + t*c) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := 0)
  filter_upwards [ht.eventually (loop_germ hr hs s i)] with t he
  rw [he]
  have h : (crossing r s i).1 + velocity s * (eventTime r s i + t*c - eventTime r s i) =
      (crossing r s i).1 + t * (c * velocity s) := by ring
  rw [h]
  rfl

theorem loop_trace_kernel (s : Bool) (i : Fin 5)
    (he : ∀ k, 2 * dot (X - center (labels i k)) W - c * velocity s = 0) :
    W = 0 ∧ c = 0 := by
  obtain ⟨hw,hc⟩ := trace_kernel (labels_strict i).injective he
  exact ⟨hw,(mul_eq_zero.mp hc).resolve_right (velocity_ne s)⟩

theorem sq_zero {U : Pt} : sq U = 0 ↔ U = 0 := by
  constructor
  · intro h
    unfold sq at h
    apply Prod.ext
    · change U.1 = 0
      nlinarith [sq_nonneg U.2.1,sq_nonneg U.2.2]
    apply Prod.ext
    · change U.2.1 = 0
      nlinarith [sq_nonneg U.1,sq_nonneg U.2.2]
    · change U.2.2 = 0
      nlinarith [sq_nonneg U.1,sq_nonneg U.2.1]
  · rintro rfl
    simp [sq]

theorem det_independent {U V W : Pt} (h : det U V W ≠ 0)
    (he : a • U + b • V + c • W = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : det (a • U + b • V + c • W) V W = a * det U V W := by
    simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h2 : det U (a • U + b • V + c • W) W = b * det U V W := by
    simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h3 : det U V (a • U + b • V + c • W) = c * det U V W := by
    simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he,show det 0 V W = 0 by simp [det]] at h1
  rw [he,show det U 0 W = 0 by simp [det]] at h2
  rw [he,show det U V 0 = 0 by simp [det]] at h3
  exact ⟨(mul_eq_zero.mp h1.symm).resolve_right h,(mul_eq_zero.mp h2.symm).resolve_right h,
    (mul_eq_zero.mp h3.symm).resolve_right h⟩

private theorem chord {w : ℝ} (hx : residual p X w = 0) (hy : residual p Y w = 0) :
    2 * dot (X - center w) (X - Y) = sq (X-Y) := by
  rw [residual_distance] at hx hy
  simp only [dot,sq,Prod.fst_sub,Prod.snd_sub] at hx hy ⊢
  linear_combination hx - hy

def pairRegular (X : Pt) (v w : ℝ) :=
  ∀ a b : ℝ, a • (X - center v) + b • (X - center w) = 0 → a = 0 ∧ b = 0

theorem pair_of_transverse_triple (hT : Function.Injective T)
    (hy : triple T p Y) (hd : normalDet T Y ≠ 0)
    (hx0 : residual p X (T 0) = 0) (hx1 : residual p X (T 1) = 0) :
    pairRegular X (T 0) (T 1) := by
  intro a b he
  by_cases h : X = Y
  · subst X
    obtain ⟨ha,hb,_⟩ := det_independent (a := a) (b := b) (c := 0) hd (by simpa using he)
    exact ⟨ha,hb⟩
  have e0 := chord hx0 (hy 0)
  have e1 := chord hx1 (hy 1)
  have e : 2 * dot (a • (X - center (T 0)) + b • (X - center (T 1))) (X-Y) =
      (a+b) * sq (X-Y) := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e0 e1 ⊢
    linear_combination a * e0 + b * e1
  rw [he,show dot 0 (X-Y) = 0 by simp [dot],mul_zero] at e
  have hab := (mul_eq_zero.mp e.symm).resolve_right (mt sq_zero.mp (sub_ne_zero.mpr h))
  have hfst := congrArg Prod.fst he
  simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sub,Prod.fst_zero,center,smul_eq_mul] at hfst
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * (T 1 - T 0) = 0 by
      linear_combination hfst - (X.1-T 1)*hab)).resolve_right
    exact sub_ne_zero.mpr (hT.ne (by decide))
  exact ⟨ha,by linarith⟩

theorem regular_triples (hT : Function.Injective T) (h : 0 < radicand T d p) :
    (∀ X, triple T p X → normalDet T X ≠ 0) ∧
    (∀ X, residual p X (T 0) = 0 → residual p X (T 1) = 0 → pairRegular X (T 0) (T 1)) := by
  constructor
  · intro X hx
    rcases ((triple_exhaust hT d).mp hx).2 with rfl|rfl <;> exact branch_transverse hT h _
  · intro X
    exact pair_of_transverse_triple hT (branch_triple h.le true) (branch_transverse hT h true)

end TestSpheres
