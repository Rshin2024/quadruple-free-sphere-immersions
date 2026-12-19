import Mathlib.Analysis.Real.Sqrt

/-!
# Local isolation of the marked triple

Relative to the moving pole, x,y,z are signed depths on the three orthogonal
approach axes. During extraction these depths are s − X₁, s − X₂, s − X₃.
A sheet relation takes its axial depth w and *squared* transverse radius Q.
Thus Q = y² + z² for the first sheet, and cyclically for the others.

The inputs are the graph cutoff and endpoint meridian data. We derive
the tail dichotomy for the entire interpolation, the unique triple in
D ≤ ρ/64, and exclusion of the spherical bubble. This file checks local
incidence. Smooth construction and embedding of the profiles and absence
of unrelated sheets in the chart are geometric inputs.
-/

noncomputable section
namespace MarkedGraph

/-- Only these two facts about the cutoff on squared normalized radii are needed. -/
structure Cutoff where
  ψ : ℝ → ℝ
  plateau : ∀ q, 0 ≤ q → q ≤ 1 / 4 → ψ q = 1
  decreasing : AntitoneOn ψ (Set.Ici 0)

/-- Signed depth of the moving graph with pole at height s. -/
def graphDepth (c : Cutoff) (r s Q : ℝ) : ℝ := s - s * c.ψ (Q / r ^ 2)

def graph (c : Cutoff) (r s : ℝ) : ℝ → ℝ → Prop :=
  fun w Q => w = graphDepth c r s Q

/-- North cap of the final round tip in depth coordinates. -/
def cap (ρ t : ℝ) : ℝ := ρ - Real.sqrt (ρ ^ 2 - t ^ 2)

/-- Use the graph radius t as parameter. On [0, ρ/4] this is also the
round tip radius. Beyond that interval the tip radius may decrease.
Extend the meridian along the unchanged base plane past the rim. -/
structure Tip (ρ : ℝ) where
  radius : ℝ → ℝ
  depth : ℝ → ℝ
  radial : ∀ t, 0 ≤ t → 0 ≤ radius t
  increasing : MonotoneOn depth (Set.Ici 0)
  common : ∀ t, 0 ≤ t → t ≤ ρ / 4 → radius t = t ∧ depth t = cap ρ t

variable {ρ r s τ t w Q D : ℝ}

def mix (τ a b : ℝ) : ℝ := (1 - τ) * a + τ * b

/-- Interpolate radii before squaring. Both endpoint evaluations
use the same meridian parameter t. -/
def rounded (c : Cutoff) (r s τ : ℝ) (A : Tip ρ) : ℝ → ℝ → Prop :=
  fun w Q => ∃ t, 0 ≤ t ∧
    w = mix τ (graphDepth c r s (t ^ 2)) (A.depth t) ∧
    Q = (mix τ t (A.radius t)) ^ 2

/-- At r = L/10 and ρ = L/100 the inequality ρ ≤ 2r holds with room to spare. -/
inductive Stage (ρ : ℝ) : (ℝ → ℝ → Prop) → Prop
  | moving (c : Cutoff) {r s : ℝ} (hr : ρ ≤ 2 * r) (hs : 0 ≤ s) :
      Stage ρ (graph c r s)
  | rounding (c : Cutoff) (A : Tip ρ) {r s τ : ℝ}
      (hr : ρ ≤ 2 * r) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
      Stage ρ (rounded c r s τ A)

def Triple (P₁ P₂ P₃ : ℝ → ℝ → Prop) (x y z : ℝ) : Prop :=
  P₁ x (y ^ 2 + z ^ 2) ∧ P₂ y (x ^ 2 + z ^ 2) ∧ P₃ z (x ^ 2 + y ^ 2)

theorem graph_flat (c : Cutoff) (hρ : 0 < ρ) (hr : ρ ≤ 2 * r)
    (hQ : 0 ≤ Q) (hsmall : Q ≤ (ρ / 4) ^ 2) :
    graphDepth c r s Q = 0 := by
  have hr' : 0 < r := by linarith
  have hq : Q / r ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr')).2
    have h := (sq_le_sq₀ hρ.le (show 0 ≤ 2 * r by linarith)).2 hr
    linarith
  unfold graphDepth
  rw [c.plateau _ (div_nonneg hQ (sq_nonneg _)) hq, mul_one, sub_self]

theorem graph_nonneg (c : Cutoff) (hs : 0 ≤ s) (hQ : 0 ≤ Q) :
    0 ≤ graphDepth c r s Q := by
  have h : c.ψ (Q / r ^ 2) ≤ c.ψ 0 :=
    c.decreasing (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (div_nonneg hQ (sq_nonneg r)))
      (div_nonneg hQ (sq_nonneg _))
  rw [c.plateau 0 le_rfl (by norm_num)] at h
  exact sub_nonneg.mpr (mul_le_of_le_one_right hs h)

theorem cap_zero (hρ : 0 < ρ) : cap ρ 0 = 0 := by
  simp [cap, Real.sqrt_sq hρ.le]

theorem cap_bounds (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : t ≤ ρ / 4) :
    0 ≤ cap ρ t ∧ ρ * cap ρ t ≤ t ^ 2 := by
  have hrad : 0 ≤ ρ ^ 2 - t ^ 2 :=
    sub_nonneg.mpr ((sq_le_sq₀ ht hρ.le).2 (by linarith))
  have hc : 0 ≤ cap ρ t :=
    sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨hρ.le, sub_le_self _ (sq_nonneg _)⟩)
  refine ⟨hc, ?_⟩
  calc
    ρ * cap ρ t ≤ (ρ + Real.sqrt (ρ ^ 2 - t ^ 2)) * cap ρ t :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hc
    _ = t ^ 2 := by unfold cap; linarith [Real.sq_sqrt hrad]

theorem edge_depth (hρ : 0 < ρ) :
    cap ρ (ρ / 4) = ρ * (1 - Real.sqrt 15 / 4) ∧ ρ / 32 < cap ρ (ρ / 4) := by
  have he : cap ρ (ρ / 4) = ρ * (1 - Real.sqrt 15 / 4) := by
    unfold cap
    rw [show ρ ^ 2 - (ρ / 4) ^ 2 = (ρ / 4) ^ 2 * 15 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ ρ / 4 by linarith)]
    ring
  have h15 : Real.sqrt 15 < 31 / 8 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨he, by linarith [mul_lt_mul_of_pos_left h15 hρ]⟩

/-- The depth at the end of the common interval forces the lower bound
everywhere afterwards, including on a narrow stem. -/
theorem tail_depth (A : Tip ρ) (hρ : 0 < ρ) (ht : ρ / 4 ≤ t) :
    ρ / 32 < A.depth t := by
  have he : 0 ≤ ρ / 4 := by linarith
  have h := A.increasing (Set.mem_Ici.mpr he) (Set.mem_Ici.mpr (he.trans ht)) ht
  rw [(A.common _ he le_rfl).2] at h
  exact (edge_depth hρ).2.trans_le h

/-- Each tail point stays radially far through half-time and axially
far after half-time. These are conclusions about the moving profile. -/
theorem tail_separation (c : Cutoff) (A : Tip ρ) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (ht : ρ / 4 ≤ t) :
    (τ ≤ 1 / 2 → ρ / 8 ≤ mix τ t (A.radius t)) ∧
    (1 / 2 < τ → ρ / 64 < mix τ (graphDepth c r s (t ^ 2)) (A.depth t)) := by
  have ht0 : 0 ≤ t := by linarith
  constructor
  · intro h
    unfold mix
    linarith [mul_nonneg hτ (A.radial _ ht0),
      mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - τ by linarith) ht0]
  · intro h
    have ha := tail_depth A hρ ht
    have hg : 0 ≤ graphDepth c r s (t ^ 2) := graph_nonneg c hs (sq_nonneg _)
    unfold mix
    linarith [mul_nonneg (sub_nonneg.mpr hτ') hg,
      mul_lt_mul_of_pos_right h (show 0 < A.depth t by linarith)]

theorem common_interval (c : Cutoff) (A : Tip ρ) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hsmall : (mix τ (graphDepth c r s (t ^ 2)) (A.depth t)) ^ 2 +
      (mix τ t (A.radius t)) ^ 2 ≤ (ρ / 64) ^ 2) :
    t < ρ / 4 := by
  by_contra! ht
  obtain ⟨early, late⟩ := tail_separation (r := r) c A hρ hs hτ hτ' ht
  have h64 : 0 ≤ ρ / 64 := by linarith
  rcases le_or_gt τ (1 / 2) with h | h
  · have hR : mix τ t (A.radius t) ≤ ρ / 64 := by
      exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hsmall) h64
    linarith [early h]
  · have hw : mix τ (graphDepth c r s (t ^ 2)) (A.depth t) ≤ ρ / 64 := by
      exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hsmall) h64
    exact (late h).not_ge hw

variable {P P₁ P₂ P₃ : ℝ → ℝ → Prop}

/-- All points on each retained sheet lie in its supporting closed
half-space. This also applies beyond the small ball. -/
theorem nonnegative (hρ : 0 < ρ) (hP : Stage ρ P) (hQ : 0 ≤ Q) (hp : P w Q) :
    0 ≤ w := by
  cases hP with
  | moving c hr hs =>
    unfold graph at hp
    rw [hp]
    exact graph_nonneg c hs hQ
  | rounding c A hr hs hτ hτ' =>
    obtain ⟨t, ht, hw, _⟩ := hp
    have h0 := (A.common 0 le_rfl (by linarith)).2
    rw [cap_zero hρ] at h0
    have ha := A.increasing (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rw [h0] at ha
    rw [hw]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ') (graph_nonneg c hs (sq_nonneg _)))
      (mul_nonneg hτ ha)

/-- The pole really lies on the sheet at every time. -/
theorem pole (hρ : 0 < ρ) (hP : Stage ρ P) : P 0 0 := by
  cases hP with
  | moving c hr hs =>
    exact (graph_flat c hρ hr le_rfl (sq_nonneg _)).symm
  | rounding c A hr hs hτ hτ' =>
    obtain ⟨hR, hw⟩ := A.common 0 le_rfl (by linarith)
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [hw, cap_zero hρ, graph_flat c hρ hr (sq_nonneg _) (by simpa using sq_nonneg (ρ / 4))]
      simp [mix]
    · simp [mix, hR]

/-- In the protected ball the graph is flat. Every interpolated tip
satisfies the same upper bound as the spherical cap, ρ w ≤ R². -/
theorem protected_depth (hρ : 0 < ρ) (hP : Stage ρ P) (hQ : 0 ≤ Q)
    (hp : P w Q) (hsmall : w ^ 2 + Q ≤ (ρ / 64) ^ 2) :
    ρ * w ≤ Q := by
  cases hP with
  | moving c hr hs =>
    unfold graph at hp
    have h4 : Q ≤ (ρ / 4) ^ 2 := by linarith [sq_nonneg w, sq_nonneg ρ]
    rw [hp, graph_flat c hρ hr hQ h4, mul_zero]
    exact hQ
  | @rounding c A r s τ hr hs hτ hτ' =>
    obtain ⟨t, ht, hw, hR⟩ := hp
    rw [hw, hR] at hsmall ⊢
    have ht' := (common_interval c A hρ hs hτ hτ' hsmall).le
    have ht2 := (sq_le_sq₀ ht (ht.trans ht')).2 ht'
    obtain ⟨hradius, hdepth⟩ := A.common _ ht ht'
    obtain ⟨hc, hc'⟩ := cap_bounds hρ ht ht'
    rw [graph_flat c hρ hr (sq_nonneg _) ht2, hdepth, hradius,
      show mix τ t t = t by unfold mix; ring,
      show mix τ 0 (cap ρ t) = τ * cap ρ t by simp [mix]]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc hτ') hρ.le).trans hc'

/-- Since 64w ≤ ρ, the quadratic cap estimate becomes 64w² ≤ R². -/
theorem protected_square (hρ : 0 < ρ) (hP : Stage ρ P) (hQ : 0 ≤ Q)
    (hp : P w Q) (hsmall : w ^ 2 + Q ≤ (ρ / 64) ^ 2) :
    64 * w ^ 2 ≤ Q := by
  have hw := nonnegative hρ hP hQ hp
  have hw' : w ≤ ρ / 64 :=
    le_of_sq_le_sq ((le_add_of_nonneg_right hQ).trans hsmall) (by linarith)
  have h := mul_le_mul_of_nonneg_right (show 64 * w ≤ ρ by linarith) hw
  linarith [protected_depth hρ hP hQ hp hsmall]

variable {x y z : ℝ}

/-- Each depth occurs twice among the three transverse squared radii.
Adding the estimates gives 64D² ≤ 2D², hence D = 0. -/
theorem unique_depths (hρ : 0 < ρ) (h₁ : Stage ρ P₁) (h₂ : Stage ρ P₂)
    (h₃ : Stage ρ P₃) (hT : Triple P₁ P₂ P₃ x y z)
    (hsmall : x ^ 2 + y ^ 2 + z ^ 2 ≤ (ρ / 64) ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hx, hy, hz⟩ := hT
  have hx' := protected_square hρ h₁ (add_nonneg (sq_nonneg _) (sq_nonneg _)) hx (by linarith)
  have hy' := protected_square hρ h₂ (add_nonneg (sq_nonneg _) (sq_nonneg _)) hy (by linarith)
  have hz' := protected_square hρ h₃ (add_nonneg (sq_nonneg _) (sq_nonneg _)) hz (by linarith)
  have hsum : 64 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linarith only [hx', hy', hz']
  refine ⟨sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_, sq_eq_zero_iff.mp ?_⟩ <;>
    linarith only [hsum, sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- For spatial coordinates x,y,z and pole (s,s,s). -/
theorem isolated (hρ : 0 < ρ) (h₁ : Stage ρ P₁) (h₂ : Stage ρ P₂)
    (h₃ : Stage ρ P₃) (hT : Triple P₁ P₂ P₃ (s - x) (s - y) (s - z))
    (hsmall : (x - s) ^ 2 + (y - s) ^ 2 + (z - s) ^ 2 ≤ (ρ / 64) ^ 2) :
    x = s ∧ y = s ∧ z = s := by
  obtain ⟨hx, hy, hz⟩ := unique_depths hρ h₁ h₂ h₃ hT (by linarith)
  exact ⟨(sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hy).symm, (sub_eq_zero.mp hz).symm⟩

/-- For signed depth coordinates x,y,z. Independent stages are permitted,
so the conclusion also covers a flat graph with two already rounded tips. -/
theorem triple_iff_pole (hρ : 0 < ρ) (h₁ : Stage ρ P₁) (h₂ : Stage ρ P₂)
    (h₃ : Stage ρ P₃) (hsmall : x ^ 2 + y ^ 2 + z ^ 2 ≤ (ρ / 64) ^ 2) :
    Triple P₁ P₂ P₃ x y z ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨fun hT => unique_depths hρ h₁ h₂ h₃ hT hsmall, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  simpa [Triple] using And.intro (pole hρ h₁) (And.intro (pole hρ h₂) (pole hρ h₃))

theorem no_other_triple (hρ : 0 < ρ) (h₁ : Stage ρ P₁) (h₂ : Stage ρ P₂)
    (h₃ : Stage ρ P₃) (hD : 0 < D) (hsmall : D ≤ ρ / 64)
    (hdist : D ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    ¬ Triple P₁ P₂ P₃ x y z := by
  intro hT
  have hD2 := (sq_le_sq₀ hD.le (hD.le.trans hsmall)).2 hsmall
  obtain ⟨rfl, rfl, rfl⟩ := unique_depths hρ h₁ h₂ h₃ hT (hdist.ge.trans hD2)
  linarith [sq_pos_of_pos hD]

/-- The entire sphere of radius δ = ρ/100 misses every retained triple,
so deleting its port cannot create a quadruple there. The flared exit
is handled separately using the half-space estimate 'nonnegative'. -/
theorem bubble_misses (hρ : 0 < ρ) (h₁ : Stage ρ P₁) (h₂ : Stage ρ P₂)
    (h₃ : Stage ρ P₃)
    (hb : (x - s) ^ 2 + (y - s) ^ 2 + (z - s) ^ 2 = (ρ / 100) ^ 2) :
    ¬ Triple P₁ P₂ P₃ (s - x) (s - y) (s - z) :=
  no_other_triple (D := ρ / 100) hρ h₁ h₂ h₃ (by linarith) (by linarith) (by linarith)

end MarkedGraph
end

#print axioms MarkedGraph.triple_iff_pole
#print axioms MarkedGraph.isolated
#print axioms MarkedGraph.no_other_triple
#print axioms MarkedGraph.bubble_misses
