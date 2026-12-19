import AccessGeneric
import SwitchRealized
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A single-sheet wall on the boundary of a specified chamber

Minimize Euclidean distance to the missed point a. At a nearest value
the displacement is perpendicular to every sheet there. A transverse
double point would force the displacement to vanish. The resulting
unique source lift has a normal line through a, with the entire open
segment free of the original surface.
-/

noncomputable section
open Set Function Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ.Access

def Nearest (f : Map) (a : Y) (x : S) : Prop :=
  ∀ y, ‖vector (f x - a)‖^2 ≤ ‖vector (f y - a)‖^2

variable {f : Map} {x : S} {a : Y}

theorem nearest_exists (hf : Imm f) (a : Y) : ∃ x, Nearest f a x := by
  have hc : Continuous (fun x => ‖vector (f x - a)‖^2) :=
    (vector.continuous.comp (hf.1.continuous.sub continuous_const)).norm.pow 2
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn ⟨GP.anchor,mem_univ _⟩ hc.continuousOn
  exact ⟨x,fun y => hx (mem_univ y)⟩

theorem Nearest.perp (h : Nearest f a x) (hf : Imm f)
    {c : S} {p : P} (hp : f (param c p) = f x) (v : P) :
    ⟪vector (f x - a),vector (derivAt f c p v)⟫ = 0 := by
  let g := fun t : ℝ => vector (f (param c (p+t • v)) - a)
  have hm : IsLocalMin (fun t => ‖g t‖^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change ‖g 0‖^2 ≤ ‖g t‖^2
    simpa [g,hp] using h (param c (p+t • v))
  have hpath : HasDerivAt (fun t : ℝ => p+t • v) v 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul _ _)
  have h₁ := ((smooth_patch hf c).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hpath (by simp)
  have hd : HasDerivAt g (vector (derivAt f c p v)) 0 :=
    vector.hasFDerivAt.comp_hasDerivAt _ (h₁.sub_const a)
  have he : g 0 = vector (f x - a) := by simp [g,hp]
  have hz := hm.hasDerivAt_eq_zero hd.norm_sq
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem Nearest.unique (h : Nearest f a x) (hf : Imm f) (hr : Pairs f)
    (ha : a ∉ range f) : ∀ y, f y = f x → y = x := by
  intro y hy
  by_contra hne
  obtain ⟨i,hi⟩ := GP.atlas y
  obtain ⟨j,hj⟩ := GP.atlas x
  let p := chartAt P (GP.origin i) y
  let q := chartAt P (GP.origin j) x
  have hp : param (GP.origin i) p = y := (chartAt P _).left_inv hi
  have hq : param (GP.origin j) q = x := (chartAt P _).left_inv hj
  have he : f (param (GP.origin i) p) = f x := by rw [hp,hy]
  have he' : f (param (GP.origin j) q) = f x := by rw [hq]
  obtain ⟨u,v,hv⟩ := hr i j p q (by rw [hp,hq]; exact hne) (he.trans he'.symm) (f x-a)
  have hh : ⟪vector (f x-a),vector (f x-a)⟫ = 0 := by
    conv_lhs => rhs; rw [← hv,map_sub]
    rw [inner_sub_right,h.perp hf he u,h.perp hf he' v,sub_self]
  have hzero : f x - a = 0 := vec_inj ((inner_self_eq_zero.mp hh).trans (map_zero _).symm)
  exact ha ⟨x,sub_eq_zero.mp hzero⟩

def N (f : Map) (x : S) := WallSwitch.normal (WallSwitch.branch f x) 0

theorem N_ne (hf : Imm f) (x : S) : N f x ≠ 0 :=
  WallSwitch.normal_ne (WallSwitch.branch_rank hf x)

theorem vector_dot (v w : Y) : ⟪vector v,vector w⟫ = WallSwitch.dot v w := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [vector,WallSwitch.dot,mul_comm]

theorem Nearest.normal_line (h : Nearest f a x) (hf : Imm f) (ha : a ∉ range f) :
    ∃ s : ℝ, s ≠ 0 ∧ a = f x + s • N f x := by
  let B := WallSwitch.branch f x
  let D := fderiv ℝ B 0
  let T := fderiv ℝ (WallSwitch.thicken B) 0
  have hi : Injective T :=
    WallSwitch.thicken_rank (WallSwitch.branch_smooth hf x) (WallSwitch.branch_rank hf x)
  have ho : Surjective T := (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hi
  obtain ⟨w,hw⟩ := ho (f x-a)
  let u := WallSwitch.transverse w
  have he : D u + w.1 • N f x = f x - a :=
    (WallSwitch.thicken_deriv (WallSwitch.branch_smooth hf x) w).symm.trans hw
  have hp : ⟪vector (N f x),vector (D u)⟫ = 0 := by
    rw [vector_dot]
    exact WallSwitch.normal_perp D u
  have hB : B = f ∘ param x := by
    funext p
    simp [B,WallSwitch.branch,WallSwitch.patch,center_zero]
  have hz : ⟪vector (f x-a),vector (D u)⟫ = 0 := by
    unfold D
    rw [hB]
    exact h.perp hf (c := x) (p := 0) (by rw [at_center]) u
  rw [← he,map_add,map_smul,inner_add_left,real_inner_smul_left,hp,mul_zero,
    add_zero,inner_self_eq_zero] at hz
  have hd : D u = 0 := vec_inj (hz.trans (map_zero _).symm)
  rw [hd,zero_add] at he
  have he' : a = f x + (-w.1) • N f x := by rw [neg_smul,he]; abel
  refine ⟨-w.1,?_,he'⟩
  intro hzero
  rw [hzero,zero_smul,add_zero] at he'
  exact ha ⟨x,he'.symm⟩

theorem Nearest.clear (h : Nearest f a x) {s r : ℝ} (hs : a = f x + s • N f x)
    (hr : |r-s| < |s|) (hf : Imm f) : f x + r • N f x ∉ range f := by
  have hn : vector (N f x) ≠ 0 := fun hz => N_ne hf x (vec_inj (hz.trans (map_zero _).symm))
  rintro ⟨y,hy⟩
  have hh := h y
  rw [hy,hs,add_sub_add_left_eq_sub,← sub_smul,map_smul,norm_smul,
    show f x - (f x + s • N f x) = -(s • N f x) by abel,
    map_neg,norm_neg,map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr hn)).not_ge
    (le_of_sq_le_sq hh (by positivity))

theorem nearest_wall (hf : Imm f) (hr : Pairs f) (ha : a ∉ range f) :
    ∃ x, Nearest f a x ∧ (∀ y, f y = f x → y = x) ∧
      ∃ s : ℝ, s ≠ 0 ∧ a = f x + s • N f x := by
  obtain ⟨x,hx⟩ := nearest_exists hf a
  exact ⟨x,hx,hx.unique hf hr ha,hx.normal_line hf ha⟩

end SphereQ.Access
end
#print axioms SphereQ.Access.nearest_wall
