import MountRegular

/-!
# Stages with a consecutive block of active fingers

During the four- and five-sphere tests the lower index is zero. During
removal it increases one step at a time. Inactive disks are literally
the original wall and use constant auxiliary parameters.
-/

noncomputable section
namespace Mount
open Set Filter Topology MarkedDisks
open TestSpheres (Pt Param z radiusSq radius residual Ready)
open SphereQ (S Map U)
open scoped ContDiff

abbrev Active (m n : ℕ) (i : Fin 5) := m ≤ i.val ∧ i.val < n

def radii (m n : ℕ) (q : Param) (i : Fin 5) :=
  if Active m n i then radius q i else 1/100

def weights (m n : ℕ) (i : Fin 5) : ℝ := if Active m n i then 1 else 0

structure Stage (m n : ℕ) (q : Param) : Prop where
  u : q.1 ≤ 1
  v : |q.2| ≤ 1/1000
  lower : ∀ i, Active m n i → (1/100:ℝ)^2 ≤ radiusSq q (z i)

variable {q : Param} {m n : ℕ} {i : Fin 5} {γ : ℝ → Param}

theorem ready_stage (h : Ready q) (m n : ℕ) : Stage m n q := by
  refine ⟨(abs_lt.mp h.small_u).2.le,h.small_v.le,fun i _ => ?_⟩
  have hv := mul_le_mul_of_nonneg_right (abs_lt.mp h.small_v).1.le
    (pow_nonneg (TestSpheres.z_pos i).le 4)
  unfold radiusSq
  linarith [(abs_lt.mp h.small_u).1,(TestSpheres.center_bounds i).1,
    (TestSpheres.z_pow i).2.2]

theorem Stage.radius_positive (h : Stage m n q) (hi : Active m n i) :
    0 < radiusSq q (z i) := lt_of_lt_of_le (by norm_num) (h.lower i hi)

theorem Stage.live_iff (h : Stage m n q) (i : Fin 5) :
    live q (radii m n q) (weights m n) i ↔ Active m n i := by
  constructor
  · rintro ⟨hs,_⟩
    by_contra hn
    simp [weights,hn] at hs
  intro hi
  exact ⟨by simp [weights,hi],by simp [radii,hi,radius,Real.sq_sqrt (h.radius_positive hi).le]⟩

theorem Stage.config (h : Stage m n q) : Config q (radii m n q) (weights m n) := by
  refine ⟨h.u,h.v,fun i => ?_⟩
  by_cases hi : Active m n i
  · have hl := (h.live_iff i).mpr hi
    have hp : 0 ≤ radii m n q i := by
      rw [radii,if_pos hi]
      exact Real.sqrt_nonneg _
    have hh := TestSpheres.radius_upper h.u h.v i
    have he := hl.2
    exact ⟨⟨(sq_le_sq₀ (by norm_num) hp).mp (by rw [he]; exact h.lower i hi),
      (sq_le_sq₀ hp (by norm_num)).mp (by rw [he]; exact hh.le)⟩,
      by rw [hl.1]; norm_num,.inl hl⟩
  refine ⟨?_,?_,.inr (by simp [radii,hi])⟩
  · norm_num [radii,rangeR,hi]
  · norm_num [weights,hi]

theorem Stage.smooth (hc : ContDiff ℝ ∞ γ) (h : ∀ t, Stage m n (γ t)) (i : Fin 5) :
    ContDiff ℝ ∞ (fun t => radii m n (γ t) i) := by
  by_cases hi : Active m n i
  · simp only [radii,if_pos hi]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (TestSpheres.radius_smooth ((h t).radius_positive hi)).comp t hc.contDiffAt
  simp only [radii,if_neg hi]
  exact contDiff_const

theorem Stage.event (h : Stage m n q) (X : Pt) :
    fourEvent q (radii m n q) (weights m n) X ↔
      ∃ a : Fin 4 → Fin 5, Function.Injective a ∧
        ∀ k, Active m n (a k) ∧ residual q X (z (a k)) = 0 := by
  simp only [fourEvent,meets,h.live_iff]

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)

def slice (m n : ℕ) (q : Param) (b : Signs) :=
  W.mounted (radii m n q) (weights m n) b

def run (m n : ℕ) (γ : ℝ → Param) (b : Signs) : SphereQ.Movie :=
  fun t => W.slice m n (γ t) b

theorem regular_run (hf : SphereQ.Imm f) (hc : ContDiff ℝ ∞ γ)
    (h : ∀ t, Stage m n (γ t)) (b : Signs) : SphereQ.Regular (W.run m n γ b) :=
  W.regular hf (Stage.smooth hc h) (s := fun _ => weights m n) (fun _ => contDiff_const)
    (fun t => (h t).config.valid) b

theorem negative_run (hf : SphereQ.Good u f) (hc : ContDiff ℝ ∞ γ)
    (h : ∀ t, Stage m n (γ t)) (b : Signs) (hv : ∀ t, (γ t).2 = 0) (hu : ∀ t, (γ t).1 < 0) :
    SphereQ.Allowed u (W.run m n γ b) :=
  W.negative_allowed hf (Stage.smooth hc h) (s := fun _ => weights m n) (fun _ => contDiff_const)
    (fun t => (h t).config) b hv hu

theorem slice_inside (hf : SphereQ.Good u f) (h : Stage m n q) (b : Signs) (y : S) :
    W.slice m n q b y ∈ u := W.inside h.config.valid hf.inside b y

theorem slice_fibre (h : Stage m n q) (b : Signs) {X : Pt} (hx : study X) (i : Fin 5) :
    Active m n i ∧ residual q X (z i) = 0 ↔
      ∃! y, W.label y = some i ∧ W.slice m n q b y = W.world X := by
  rw [← h.live_iff i]
  exact W.world_meets h.config b hx i

theorem slice_event (hf : SphereQ.Free f) (h : Stage m n q) (b : Signs) (Y : Pt) :
    TestSpheres.fourDistinct (W.slice m n q b) Y ↔
      ∃ a : Fin 4 → Fin 5, Function.Injective a ∧
        ∀ k, Active m n (a k) ∧ residual q (W.localPoint Y) (z (a k)) = 0 :=
  (W.four_iff hf h.config b Y).trans (h.event _)

theorem empty (n : ℕ) (q : Param) (b : Signs) : W.slice n n q b = f := by
  have he : weights n n = 0 := by
    funext i
    have hi : ¬Active n n i := by unfold Active; omega
    simp [weights,hi]
  rw [slice,he,W.mounted_zero]

end Window
end Mount
