import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of the normal disks of a radial bend

The parameter interval may be closed. All derivatives used in the Taylor bound are
within the interval, so it applies at both ends, and the two parameters may be
in either order. The abstract separation theorem needs no upper bound on speed.

The final section instantiates the estimates on the prescribed sign-by-sign
centerline with a concrete smooth cutoff. Its first derivative is positive
on the entire open transition interval. The two-primitive construction
provides the same bounds as smoothing a ramp. The file addresses the
centerline and normal bundle, leaving the attachment collars and global
regular homotopy outside its scope.
-/

open Set Filter
open scoped RealInnerProductSpace Topology

namespace MarkedBend

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {γ v a : ℝ → E} {K s t : ℝ}

/-- Sharp quadratic remainder bound, assuming only a Lipschitz velocity.
Apply the mean value inequality with a quadratic comparison function on the
parameterized segment from s to t. -/
theorem remainder_of_lipschitz_velocity
    (hc : Convex ℝ I)
    (hd : ∀ q ∈ I, HasDerivWithinAt γ (v q) I q)
    (hv : ∀ x ∈ I, ∀ y ∈ I, ‖v y - v x‖ ≤ K * ‖y - x‖)
    (hs : s ∈ I) (ht : t ∈ I) :
    ‖γ t - γ s - (t - s) • v s‖ ≤ K / 2 * (t - s) ^ 2 := by
  let p : ℝ → ℝ := fun u => s + u * (t - s)
  have hp : MapsTo p (Icc 0 1) I := fun _ hu => hc.add_smul_sub_mem hs ht hu
  let R : ℝ → E := fun u => γ (p u) - γ s - (u * (t - s)) • v s
  let W : ℝ → E := fun u => (t - s) • (v (p u) - v s)
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (W u) (Icc 0 1) u := by
    intro u hu
    have hl : HasDerivAt (fun z => z * (t - s)) (t - s) u := by
      simpa using (hasDerivAt_id' u).mul_const (t - s)
    have hp' : HasDerivAt p (t - s) u := hl.const_add s
    have h := (hd (p u) (hp hu)).scomp u hp'.hasDerivWithinAt hp
    dsimp only [W]
    rw [smul_sub]
    exact (h.sub_const (γ s)).sub (hl.smul_const (v s)).hasDerivWithinAt
  let B : ℝ → ℝ := fun u => K / 2 * (t - s) ^ 2 * u ^ 2
  let D : ℝ → ℝ := fun u => K * (t - s) ^ 2 * u
  have hB : ∀ u, HasDerivAt B (D u) u := by
    intro u
    convert! ((hasDerivAt_id' u).pow 2).const_mul (K / 2 * (t - s) ^ 2) using 1
    dsimp [D]
    ring
  have hb : ∀ u ∈ Ico (0 : ℝ) 1, ‖W u‖ ≤ D u := by
    intro u hu
    dsimp only [W, D]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hv s hs (p u) (hp (Ico_subset_Icc_self hu)))
      (norm_nonneg _)).trans_eq ?_
    simp only [p, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
    calc
      _ = K * |t - s| ^ 2 * u := by ring
      _ = _ := by rw [sq_abs]
  have h0 : ‖R 0‖ ≤ B 0 := by simp [R, p, B]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu => (hR u hu).continuousWithinAt)
    (fun u hu => (hR u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) h0 hB hb (right_mem_Icc.mpr zero_le_one)
  simpa [R, p, B] using h

/-- The actual bounded second derivative supplies the velocity bound. -/
theorem remainder_of_acceleration
    (hc : Convex ℝ I)
    (hd : ∀ q ∈ I, HasDerivWithinAt γ (v q) I q)
    (ha : ∀ q ∈ I, HasDerivWithinAt v (a q) I q)
    (hb : ∀ q ∈ I, ‖a q‖ ≤ K)
    (hs : s ∈ I) (ht : t ∈ I) :
    ‖γ t - γ s - (t - s) • v s‖ ≤ K / 2 * (t - s) ^ 2 :=
  remainder_of_lipschitz_velocity hc hd
    (fun _ hx _ hy => hc.norm_image_sub_le_of_norm_hasDerivWithin_le ha hb hx hy) hs ht

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The only properties of a bend needed for separation. In particular, radiality
also entails nonnegative parameters on the domain. -/
structure Bend (I : Set ℝ) (γ v a : ℝ → E) (K : ℝ) : Prop where
  convex : Convex ℝ I
  radial : ∀ q ∈ I, ‖γ q‖ = q
  velocity : ∀ q ∈ I, HasDerivWithinAt γ (v q) I q
  acceleration : ∀ q ∈ I, HasDerivWithinAt v (a q) I q
  bound : ∀ q ∈ I, ‖a q‖ ≤ K

namespace Bend

variable {I : Set ℝ} {γ v a : ℝ → E} {K s t ε : ℝ} {n m : E}
    (b : Bend I γ v a K)

include b

theorem chord (hs : s ∈ I) (ht : t ∈ I) :
    |t - s| ≤ ‖γ t - γ s‖ := by
  simpa only [b.radial _ hs, b.radial _ ht] using abs_norm_sub_norm_le (γ t) (γ s)

theorem speed (hs : s ∈ I) (hu : UniqueDiffWithinAt ℝ I s) : 1 ≤ ‖v s‖ := by
  have : (𝓝[I \ {s}] s).NeBot := accPt_principal_iff_nhdsWithin.mp hu.accPt
  apply ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp (b.velocity s hs)).norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t ≠ s := ht.2
  rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div,
    one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact b.chord hs ht.1

/-- The normal component of any chord is quadratically small. -/
theorem normal_chord (hs : s ∈ I) (ht : t ∈ I)
    (hn : ⟪n, v s⟫ = 0) (hr : ‖n‖ ≤ ε) :
    ⟪n, γ t - γ s⟫ ≤ K * ε / 2 * ‖γ t - γ s‖ ^ 2 := by
  have hK := (norm_nonneg _).trans (b.bound s hs)
  have hε := (norm_nonneg n).trans hr
  have hc : (t - s) ^ 2 ≤ ‖γ t - γ s‖ ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (b.chord hs ht)
  have hrem := remainder_of_acceleration b.convex b.velocity b.acceleration b.bound hs ht
  calc
    ⟪n, γ t - γ s⟫ = ⟪n, γ t - γ s - (t - s) • v s⟫ := by
      rw [inner_sub_right n (γ t - γ s), real_inner_smul_right, hn, mul_zero, sub_zero]
    _ ≤ ‖n‖ * ‖γ t - γ s - (t - s) • v s‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ε * (K / 2 * (t - s) ^ 2) := mul_le_mul hr hrem (norm_nonneg _) hε
    _ = K * ε / 2 * (t - s) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- Quantitative nearest-point inequality, also valid at an endpoint. -/
theorem nearest_sq (hs : s ∈ I) (ht : t ∈ I)
    (hn : ⟪n, v s⟫ = 0) (hr : ‖n‖ ≤ ε) :
    ‖n‖ ^ 2 + (1 - K * ε) * ‖γ t - γ s‖ ^ 2 ≤ ‖γ s + n - γ t‖ ^ 2 := by
  rw [show γ s + n - γ t = n - (γ t - γ s) by abel, norm_sub_sq_real n]
  linarith only [b.normal_chord hs ht hn hr]

/-- The normal foot is the unique closest point of the centerline. -/
theorem strict_nearest (hs : s ∈ I) (ht : t ∈ I) (hst : s ≠ t)
    (hn : ⟪n, v s⟫ = 0) (hr : ‖n‖ ≤ ε) (hsmall : K * ε < 1) :
    ‖n‖ < ‖γ s + n - γ t‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hch := (abs_pos.mpr (sub_ne_zero.mpr hst.symm)).trans_le (b.chord hs ht)
  have hpos := mul_pos (sub_pos.mpr hsmall) (sq_pos_of_pos hch)
  exact (lt_add_of_pos_right _ hpos).trans_le (b.nearest_sq hs ht hn hr)

/-- Separation of arbitrary points on the two closed normal disks. The
center projection on the resulting tube has Lipschitz constant 1/(1-Kε)
when Kε < 1. -/
theorem separation (hs : s ∈ I) (ht : t ∈ I)
    (hn : ⟪n, v s⟫ = 0) (hr : ‖n‖ ≤ ε)
    (hm : ⟪m, v t⟫ = 0) (hr' : ‖m‖ ≤ ε) :
    (1 - K * ε) * ‖γ t - γ s‖ ≤ ‖(γ t + m) - (γ s + n)‖ := by
  rcases (norm_nonneg (γ t - γ s)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact norm_nonneg _
  have hn' := b.normal_chord hs ht hn hr
  have hm' := b.normal_chord ht hs hm hr'
  rw [← neg_sub (γ t) (γ s), inner_neg_right, norm_neg] at hm'
  apply (mul_le_mul_iff_left₀ hp).mp
  refine le_trans ?_ ((le_abs_self _).trans
    (abs_real_inner_le_norm ((γ t + m) - (γ s + n)) (γ t - γ s)))
  rw [show (γ t + m) - (γ s + n) = (γ t - γ s) + m - n by abel,
    inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  linarith only [hn', hm']

/-- Equality of two tube points determines both the base and the normal vector. -/
theorem normal_disks_injective (hs : s ∈ I) (ht : t ∈ I)
    (hn : ⟪n, v s⟫ = 0) (hr : ‖n‖ ≤ ε)
    (hm : ⟪m, v t⟫ = 0) (hr' : ‖m‖ ≤ ε)
    (hsmall : K * ε < 1) (he : γ s + n = γ t + m) : s = t ∧ n = m := by
  have h := b.separation hs ht hn hr hm hr'
  rw [he, sub_self, norm_zero] at h
  have hst : s = t := by
    by_contra hne
    have hp := (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))).trans_le (b.chord hs ht)
    exact (mul_pos (sub_pos.mpr hsmall) hp).not_ge h
  subst t
  exact ⟨rfl, add_left_cancel he⟩

/-- Quantitative differential estimate for the normal map (s,n) ↦ γ(s)+n.
The tangent condition is obtained by differentiating ⟪n,v(s)⟫ = 0 in the
direction (u,w). It accounts for the motion of the normal planes. -/
theorem differential_bound (hs : s ∈ I) (hu : UniqueDiffWithinAt ℝ I s)
    (hr : ‖n‖ ≤ ε) {u : ℝ} {w : E}
    (htan : ⟪w, v s⟫ + u * ⟪n, a s⟫ = 0) :
    (1 - K * ε) * |u| ≤ ‖u • v s + w‖ := by
  have hv := b.speed hs hu
  have hK := (norm_nonneg _).trans (b.bound s hs)
  have hε := (norm_nonneg n).trans hr
  have hna : ⟪n, a s⟫ ≤ K * ε := by
    rw [mul_comm]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hr (b.bound s hs) (norm_nonneg _) hε))
  have hcoef : (1 - K * ε) * ‖v s‖ ≤ ‖v s‖ ^ 2 - ⟪n, a s⟫ := by
    have h1 := mul_le_mul_of_nonneg_left hv (norm_nonneg (v s))
    have h2 := mul_le_mul_of_nonneg_left hv (mul_nonneg hK hε)
    linarith only [h1, h2, hna]
  have hip : ⟪u • v s + w, v s⟫ = u * (‖v s‖ ^ 2 - ⟪n, a s⟫) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith only [htan]
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hv)).mp
  calc
    _ = |u| * ((1 - K * ε) * ‖v s‖) := by ring
    _ ≤ |u| * |‖v s‖ ^ 2 - ⟪n, a s⟫| :=
      mul_le_mul_of_nonneg_left (hcoef.trans (le_abs_self _)) (abs_nonneg _)
    _ = |⟪u • v s + w, v s⟫| := by rw [hip, abs_mul]
    _ ≤ _ := abs_real_inner_le_norm _ _

/-- Trivial kernel on the tangent space of the normal bundle, valid also
over the boundary of a nondegenerate closed interval. -/
theorem differential_injective (hs : s ∈ I) (hu : UniqueDiffWithinAt ℝ I s)
    (hr : ‖n‖ ≤ ε) (hsmall : K * ε < 1) {u : ℝ} {w : E}
    (htan : ⟪w, v s⟫ + u * ⟪n, a s⟫ = 0)
    (hker : u • v s + w = 0) : u = 0 ∧ w = 0 := by
  have h := b.differential_bound hs hu hr htan
  rw [hker, norm_zero] at h
  have hzero : u = 0 := by
    by_contra hne
    exact (mul_pos (sub_pos.mpr hsmall) (abs_pos.mpr hne)).not_ge h
  subst u
  simpa using hker

/-- A differentiable path in the normal bundle with stationary image has
stationary base coordinate and stationary normal vector. This derives both
linearized equations from actual derivatives, including one-sided ones. -/
theorem stationary_path {J : Set ℝ} {z u : ℝ} {w : E} {p : ℝ → ℝ} {N : ℝ → E}
    (hz : z ∈ J) (hJ : UniqueDiffWithinAt ℝ J z) (hp : MapsTo p J I)
    (hu : UniqueDiffWithinAt ℝ I (p z))
    (hp' : HasDerivWithinAt p u J z) (hN' : HasDerivWithinAt N w J z)
    (hn : ∀ y ∈ J, ⟪N y, v (p y)⟫ = 0)
    (hr : ‖N z‖ ≤ ε) (hsmall : K * ε < 1)
    (hzero : HasDerivWithinAt (fun y => γ (p y) + N y) 0 J z) :
    u = 0 ∧ w = 0 := by
  apply b.differential_injective (hp hz) hu hr hsmall
  · have h := hN'.inner ℝ ((b.acceleration (p z) (hp hz)).scomp z hp' hp)
    have h' := (hasDerivWithinAt_const z J (0 : ℝ)).congr hn (hn z hz)
    have hh := (h.derivWithin hJ).symm.trans (h'.derivWithin hJ)
    simpa only [Function.comp_apply, real_inner_smul_right, add_comm] using hh
  · have h := ((b.velocity (p z) (hp hz)).scomp z hp' hp).add hN'
    exact (h.derivWithin hJ).symm.trans (hzero.derivWithin hJ)

/-- The closed-radius disk bundle, equipped with the subspace metric
from the max metric on ℝ × E. The base interval need not be compact. -/
abbrev DiskBundle (I : Set ℝ) (v : ℝ → E) (ε : ℝ) :=
  {x : ℝ × E // x.1 ∈ I ∧ ⟪x.2, v x.1⟫ = 0 ∧ ‖x.2‖ ≤ ε}

/-- Evaluation of the normal map, independent of a normal frame. -/
def tube (γ : ℝ → E) (x : DiskBundle I v ε) := γ x.val.1 + x.val.2

/-- The inverse estimate controls both the parameter and the normal vector. -/
theorem tube_antilipschitz (hsmall : K * ε < 1) :
    AntilipschitzWith ⟨1 + 1 / (1 - K * ε), by
      have := sub_pos.mpr hsmall
      positivity⟩ (tube (I := I) (v := v) (ε := ε) γ) := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨⟨t,m⟩, ht, hm, hr'⟩ ⟨⟨s,n⟩, hs, hn, hr⟩
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
  change max |t - s| ‖m - n‖ ≤ (1 + 1 / (1 - K * ε)) * ‖(γ t + m) - (γ s + n)‖
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have h : ‖γ t - γ s‖ ≤ ‖(γ t + m) - (γ s + n)‖ / (1 - K * ε) := by
    rw [le_div_iff₀ (sub_pos.mpr hsmall), mul_comm]
    exact b.separation hs ht hn hr hm hr'
  apply max_le
  · exact ((b.chord hs ht).trans h).trans (le_add_of_nonneg_left (norm_nonneg _))
  · calc
      _ = ‖((γ t + m) - (γ s + n)) - (γ t - γ s)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le_of_le le_rfl h

/-- The normal map is a topological embedding, without any compactness
or finite-dimensionality hypothesis. -/
theorem tube_embedding (hsmall : K * ε < 1) :
    Topology.IsEmbedding (tube (I := I) (v := v) (ε := ε) γ) := by
  have hγ : ContinuousOn γ I := fun q hq => (b.velocity q hq).continuousWithinAt
  have hp : Continuous (fun x : DiskBundle I v ε => x.val.1) :=
    continuous_fst.comp continuous_subtype_val
  apply (b.tube_antilipschitz hsmall).isEmbedding
  exact (hγ.comp_continuous hp fun x => x.property.1).add
    (continuous_snd.comp continuous_subtype_val)

end Bend

/-! ## The rescaled bend used in the construction -/

/-- A unit path extended to the real line. -/
structure Direction (ν ν₁ ν₂ : ℝ → E) : Prop where
  unit : ∀ t, ‖ν t‖ = 1
  first : ∀ t, HasDerivAt ν (ν₁ t) t
  second : ∀ t, HasDerivAt ν₁ (ν₂ t) t
  speed : ∀ t, ‖ν₁ t‖ ≤ 9
  accel : ∀ t, ‖ν₂ t‖ ≤ 421

/-- Assumptions on the smooth step actually used in the estimate. -/
structure StepBounds (S S₁ S₂ : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt S (S₁ t) t
  second : ∀ t, HasDerivAt S₁ (S₂ t) t
  speed : ∀ t, |S₁ t| ≤ 2
  accel : ∀ t, |S₂ t| ≤ 16
  left : ∀ t, t < 0 → S₁ t = 0 ∧ S₂ t = 0

section Rescaling

variable {I : Set ℝ} {ν ν₁ ν₂ : ℝ → E} {S S₁ S₂ T T₁ T₂ : ℝ → ℝ}
  {L r : ℝ}

private theorem norm_scalar {x c : ℝ} {u : E} {d : ℝ}
    (hx : |x| ≤ c) (hu : ‖u‖ ≤ d) : ‖x • u‖ ≤ c * d := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hx hu (norm_nonneg _) ((abs_nonneg _).trans hx)

/-- The velocity and acceleration are the ordinary derivatives of the
globally extended curve. -/
abbrev CanonicalBend (I : Set ℝ) (γ : ℝ → E) (K : ℝ) :=
  Bend I γ (deriv γ) (deriv (deriv γ)) K

/-- The acceleration bound for a cutoff angular path. All nonzero derivatives
of the parameter function lie at q ≤ 6L. -/
theorem Direction.bend (h : Direction ν ν₁ ν₂)
    (hc : Convex ℝ I) (hI : ∀ q ∈ I, 0 ≤ q) (hL : 0 < L)
    (hT : ∀ q, HasDerivAt T (T₁ q) q)
    (hT' : ∀ q, HasDerivAt T₁ (T₂ q) q)
    (h1 : ∀ q, |T₁ q| ≤ 1 / L) (h2 : ∀ q, |T₂ q| ≤ 4 / L ^ 2)
    (hflat : ∀ q, 6 * L < q → T₁ q = 0 ∧ T₂ q = 0) :
    CanonicalBend I (fun q => q • ν (T q)) (3000 / L) := by
  let P := ν ∘ T
  let P₁ : ℝ → E := fun q => T₁ q • ν₁ (T q)
  let P₂ : ℝ → E := fun q => T₁ q • (T₁ q • ν₂ (T q)) + T₂ q • ν₁ (T q)
  have hP (q : ℝ) : HasDerivAt P (P₁ q) q := (h.first (T q)).scomp q (hT q)
  have hP' (q : ℝ) : HasDerivAt P₁ (P₂ q) q :=
    (hT' q).fun_smul ((h.second (T q)).scomp q (hT q))
  let V : ℝ → E := fun q => q • P₁ q + P q
  let A : ℝ → E := fun q => q • P₂ q + P₁ q + P₁ q
  have hV (q : ℝ) : HasDerivAt (fun z => z • ν (T z)) (V q) q :=
    ((hasDerivAt_id' q).fun_smul (hP q)).congr_deriv (by rw [one_smul])
  have hA (q : ℝ) : HasDerivAt V (A q) q :=
    (((hasDerivAt_id' q).fun_smul (hP' q)).fun_add (hP q)).congr_deriv (by rw [one_smul])
  unfold CanonicalBend
  rw [show deriv (fun q => q • ν (T q)) = V from funext fun q => (hV q).deriv,
    show deriv V = A from funext fun q => (hA q).deriv]
  refine ⟨hc, ?_, fun q _ => (hV q).hasDerivWithinAt,
    fun q _ => (hA q).hasDerivWithinAt, ?_⟩
  · intro q hq
    rw [norm_smul_of_nonneg (hI q hq), h.unit, mul_one]
  · intro q hq
    dsimp only [A]
    by_cases hq6 : q ≤ 6 * L
    · have hP₁ : ‖P₁ q‖ ≤ 1 / L * 9 := norm_scalar (h1 q) (h.speed _)
      have hP₂ : ‖P₂ q‖ ≤ 1 / L * (1 / L * 421) + 4 / L ^ 2 * 9 :=
        norm_add_le_of_le (norm_scalar (h1 q) (norm_scalar (h1 q) (h.accel _)))
          (norm_scalar (h2 q) (h.speed _))
      have hq' : |q| ≤ 6 * L := by rwa [abs_of_nonneg (hI q hq)]
      refine (norm_add_le_of_le (norm_add_le_of_le (norm_scalar hq' hP₂) hP₁) hP₁).trans ?_
      field_simp
      norm_num
    · obtain ⟨hz, hz'⟩ := hflat q (lt_of_not_ge hq6)
      simpa only [P₁, P₂, hz, hz', zero_smul, smul_zero, add_zero, norm_zero]
        using (show 0 ≤ 3000 / L by positivity)

/-- Actual smoothed rescaling, with homotopy parameter r in [0,1]. -/
theorem Direction.rescaled (h : Direction ν ν₁ ν₂) (hS : StepBounds S S₁ S₂)
    (hc : Convex ℝ I) (hI : ∀ q ∈ I, 0 ≤ q) (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1) :
    CanonicalBend I (fun q => q • ν (r * S ((6 * L - q) / (2 * L)))) (3000 / L) := by
  let p : ℝ → ℝ := fun q => (6 * L - q) / (2 * L)
  let d : ℝ := -1 / (2 * L)
  have hp (q : ℝ) : HasDerivAt p d q :=
    ((hasDerivAt_id' q).const_sub (6 * L)).div_const (2 * L)
  have hd : |d| = 1 / (2 * L) := by
    rw [show d = -1 / (2 * L) by rfl, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  have hr' : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  apply h.bend (T := fun q => r * S (p q))
    (T₁ := fun q => r * (S₁ (p q) * d)) (T₂ := fun q => r * (S₂ (p q) * d * d)) hc hI hL
  · intro q
    exact ((hS.first (p q)).comp q (hp q)).const_mul r
  · intro q
    exact ((((hS.second (p q)).comp q (hp q)).mul_const d).const_mul r)
  · intro q
    rw [abs_mul, abs_mul, hd]
    calc
      _ ≤ 1 * (2 * (1 / (2 * L))) := by gcongr; exact hS.speed _
      _ = _ := by ring
  · intro q
    rw [abs_mul, abs_mul, abs_mul, hd]
    calc
      _ ≤ 1 * (16 * (1 / (2 * L)) * (1 / (2 * L))) := by gcongr; exact hS.accel _
      _ = _ := by field_simp; ring
  · intro q hq
    have hpq : p q < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hq) (by positivity)
    obtain ⟨h1, h2⟩ := hS.left _ hpq
    simp [h1, h2]

/-- On the specified radius budget the exact lower factor is at least 0.997. -/
theorem scale_margin {ε : ℝ} (hL : 0 < L) (hε : ε ≤ L / 1000000) :
    (997 : ℝ) / 1000 ≤ 1 - 3000 / L * ε := by
  have hh := mul_le_mul_of_nonneg_left hε (show 0 ≤ 3000 / L by positivity)
  rw [show 3000 / L * (L / 1000000) = 3 / 1000 by field_simp; ring] at hh
  linarith only [hh]

end Rescaling

section Normalization

private theorem normalized_derivative {r : ℝ → ℝ} {f : ℝ → E} {x d : ℝ} {v : E}
    (hr : HasDerivAt r d x) (hf : HasDerivAt f v x) (hx : r x ≠ 0) :
    HasDerivAt (fun t => (r t)⁻¹ • f t)
      ((r x)⁻¹ • (v - d • ((r x)⁻¹ • f x))) x := by
  apply ((hr.inv hx).fun_smul hf).congr_deriv
  simp only [Pi.inv_apply, smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

private theorem orthogonal_part {u : E} (hu : ‖u‖ = 1) (y : E) :
    ‖y - ⟪u, y⟫ • u‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
    sq_abs, real_inner_comm u y]
  linarith only [sq_nonneg ⟪u, y⟫]

/-- Normalizing a vector of length at least √2 with derivative bounds 12 and
288 gives the required first and second derivative bounds on the unit path. -/
theorem normalize_direction {H H₁ H₂ : ℝ → E}
    (h1 : ∀ t, HasDerivAt H (H₁ t) t) (h2 : ∀ t, HasDerivAt H₁ (H₂ t) t)
    (hl : ∀ t, 2 ≤ ‖H t‖ ^ 2) (hv : ∀ t, ‖H₁ t‖ ≤ 12) (ha : ∀ t, ‖H₂ t‖ ≤ 288) :
    ∃ ν₁ ν₂, Direction (fun t => ‖H t‖⁻¹ • H t) ν₁ ν₂ := by
  let R : ℝ → ℝ := fun t => ‖H t‖
  let ν : ℝ → E := fun t => (R t)⁻¹ • H t
  let d : ℝ → ℝ := fun t => ⟪ν t, H₁ t⟫
  let A : ℝ → E := fun t => H₁ t - d t • ν t
  let ν₁ : ℝ → E := fun t => (R t)⁻¹ • A t
  let A₁ : ℝ → E := fun t =>
    H₂ t - (d t • ν₁ t + (⟪ν t, H₂ t⟫ + ⟪ν₁ t, H₁ t⟫) • ν t)
  let ν₂ : ℝ → E := fun t => (R t)⁻¹ • (A₁ t - d t • ν₁ t)
  have hr (t : ℝ) : 0 < R t := by
    have h : 1 ≤ ‖H t‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith [hl t])
    exact zero_lt_one.trans_le h
  have hu (t : ℝ) : ‖ν t‖ = 1 := by
    rw [show ν t = (R t)⁻¹ • H t by rfl, norm_smul_of_nonneg (inv_nonneg.mpr (hr t).le)]
    exact inv_mul_cancel₀ (hr t).ne'
  have hd (t : ℝ) : HasDerivAt R (d t) t := by
    have ht := (h1 t).norm_sq.sqrt (pow_ne_zero 2 (hr t).ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at ht
    apply ht.congr_deriv
    dsimp only [d, ν, R]
    rw [real_inner_smul_left, inv_mul_eq_div]
    ring
  have hν (t : ℝ) : HasDerivAt ν (ν₁ t) t := normalized_derivative (hd t) (h1 t) (hr t).ne'
  have hA (t : ℝ) : HasDerivAt A (A₁ t) t :=
    (h2 t).fun_sub (((hν t).inner ℝ (h2 t)).fun_smul (hν t))
  have hν₁ (t : ℝ) : HasDerivAt ν₁ (ν₂ t) t :=
    normalized_derivative (hd t) (hA t) (hr t).ne'
  have hV (t : ℝ) : ‖ν₁ t‖ ≤ 12 / R t := by
    dsimp only [ν₁, A, d]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hr t).le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((orthogonal_part (hu t) _).trans (hv t)) (hr t).le
  refine ⟨ν₁, ν₂, hu, hν, hν₁, ?_, ?_⟩
  · intro t
    refine (hV t).trans ((div_le_iff₀ (hr t)).mpr ?_)
    apply (sq_le_sq₀ (by norm_num) (by have := hr t; positivity)).mp
    have h : 2 ≤ R t ^ 2 := hl t
    linarith only [h]
  · intro t
    have hr' := hr t
    have hD : |d t| ≤ 12 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hu, one_mul]
      exact hv t
    have hD₁ : ‖d t • ν₁ t‖ ≤ 12 * (12 / R t) := norm_scalar hD (hV t)
    have hX : ‖⟪ν₁ t, H₁ t⟫ • ν t‖ ≤ 12 / R t * 12 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hV t) (hv t) (norm_nonneg _) (by positivity))
    have hY := (orthogonal_part (hu t) (H₂ t)).trans (ha t)
    have hsum : ‖A₁ t - d t • ν₁ t‖ ≤
        (288 + 12 / R t * 12) + 12 * (12 / R t) + 12 * (12 / R t) := by
      rw [show A₁ t - d t • ν₁ t =
        H₂ t - ⟪ν t, H₂ t⟫ • ν t - ⟪ν₁ t, H₁ t⟫ • ν t - d t • ν₁ t - d t • ν₁ t by
          dsimp only [A₁]; rw [add_smul]; abel]
      exact norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le hY hX) hD₁) hD₁
    dsimp only [ν₂]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr'.le), inv_mul_eq_div, div_le_iff₀ hr']
    refine hsum.trans ?_
    have h : 2 ≤ R t ^ 2 := hl t
    have h' : 288 ≤ 205 * R t :=
      (sq_le_sq₀ (by norm_num) (by positivity)).mp (by linarith only [h])
    field_simp
    linarith only [h, mul_le_mul_of_nonneg_right h' hr'.le]

end Normalization

/-! ## The three successive coordinate changes -/

/-- The step and its first two derivatives, constant at and beyond the ends.
Strict positivity of the first derivative will only be needed for crossings. -/
structure Step (S S₁ S₂ : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt S (S₁ t) t
  second : ∀ t, HasDerivAt S₁ (S₂ t) t
  speed : ∀ t, |S₁ t| ≤ 2
  accel : ∀ t, |S₂ t| ≤ 16
  low : ∀ t, t ≤ 0 → S t = 0 ∧ S₁ t = 0 ∧ S₂ t = 0
  high : ∀ t, 1 ≤ t → S t = 1 ∧ S₁ t = 0 ∧ S₂ t = 0
  range : ∀ t, S t ∈ Icc (0 : ℝ) 1

namespace Step

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Zero-based coordinate indexing. -/
def phase (i : Fin 3) (t : ℝ) := 3 * t - i.val

def raw (S : ℝ → ℝ) (a : Fin 3 → ℝ) (t : ℝ) : Space :=
  WithLp.toLp 2 fun i => a i + (1 - a i) * S (phase i t)

def raw₁ (S₁ : ℝ → ℝ) (a : Fin 3 → ℝ) (t : ℝ) : Space :=
  WithLp.toLp 2 fun i => (1 - a i) * (S₁ (phase i t) * 3)

def raw₂ (S₂ : ℝ → ℝ) (a : Fin 3 → ℝ) (t : ℝ) : Space :=
  WithLp.toLp 2 fun i => (1 - a i) * (S₂ (phase i t) * 3 * 3)

def direction (S : ℝ → ℝ) (a : Fin 3 → ℝ) (t : ℝ) :=
  ‖raw S a t‖⁻¹ • raw S a t

def center (S : ℝ → ℝ) (a : Fin 3 → ℝ) (L r q : ℝ) :=
  q • direction S a (r * S ((6 * L - q) / (2 * L)))

variable {S S₁ S₂ : ℝ → ℝ} {a : Fin 3 → ℝ} (st : Step S S₁ S₂)
    (ha : ∀ i, a i = -1 ∨ a i = 1)

private theorem phase_deriv (i : Fin 3) (t : ℝ) : HasDerivAt (phase i) 3 t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul 3).sub_const (i.val : ℝ)

private theorem coords_deriv {f : ℝ → Space} {v : Space} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun z => f z i) (v i) t) : HasDerivAt f v t := by
  have hf : HasDerivAt (fun z => (f z).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hf

include st in
theorem raw_first (a : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (raw S a) (raw₁ S₁ a t) t := by
  apply coords_deriv
  intro i
  exact (((st.first (phase i t)).comp t (phase_deriv i t)).const_mul (1 - a i)).const_add (a i)

include st in
theorem raw_second (a : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (raw₁ S₁ a) (raw₂ S₂ a t) t := by
  apply coords_deriv
  intro i
  exact (((st.second (phase i t)).comp t (phase_deriv i t)).mul_const 3).const_mul (1 - a i)

/-- At most one phase can be interior to the active interval. -/
private theorem active (t : ℝ) :
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → phase i t ≤ 0 ∨ 1 ≤ phase i t := by
  by_cases h : 3 * t ≤ 1
  · refine ⟨0, fun i hi => Or.inl ?_⟩
    have h' : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
    exact sub_nonpos.mpr (h.trans h')
  by_cases h' : 3 * t ≤ 2
  · refine ⟨1, fun i hi => ?_⟩
    rcases (show i.val = 0 ∨ i.val = 2 by omega) with hi' | hi'
    · right; simp only [phase, hi', Nat.cast_zero, sub_zero]; exact (not_le.mp h).le
    · left; simp only [phase, hi', Nat.cast_ofNat]; linarith
  · refine ⟨2, fun i hi => Or.inr ?_⟩
    have hi' : (i.val : ℝ) ≤ 1 := by exact_mod_cast (show i.val ≤ 1 by omega)
    dsimp only [phase]
    linarith

include st ha

/-- The two fixed coordinates have absolute value one and zero derivatives. -/
theorem fixed_coords (t : ℝ) :
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j →
      |raw S a t i| = 1 ∧ raw₁ S₁ a t i = 0 ∧ raw₂ S₂ a t i = 0 := by
  obtain ⟨j, hj⟩ := active t
  refine ⟨j, fun i hi => ?_⟩
  change |a i + (1 - a i) * S (phase i t)| = 1 ∧
    (1 - a i) * (S₁ (phase i t) * 3) = 0 ∧ (1 - a i) * (S₂ (phase i t) * 3 * 3) = 0
  rcases hj i hi with hh | hh
  · obtain ⟨h0, h1, h2⟩ := st.low _ hh
    rcases ha i with hs | hs <;> simp [hs, h0, h1, h2]
  · obtain ⟨h0, h1, h2⟩ := st.high _ hh
    rcases ha i with hs | hs <;> norm_num [hs, h0, h1, h2]

theorem raw_bounds (t : ℝ) :
    2 ≤ ‖raw S a t‖ ^ 2 ∧ ‖raw S a t‖ ^ 2 ≤ 3 ∧
    ‖raw₁ S₁ a t‖ ≤ 12 ∧ ‖raw₂ S₂ a t‖ ≤ 288 := by
  obtain ⟨j, hj⟩ := st.fixed_coords ha t
  have hsq : ‖raw S a t‖ ^ 2 = 2 + |raw S a t j| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hf (i : Fin 3) : ‖raw S a t i‖ ^ 2 =
        1 + if i = j then |raw S a t j| ^ 2 - 1 else 0 := by
      rw [Real.norm_eq_abs]
      split
      · subst i; ring
      · next h => rw [(hj i h).1]; norm_num
    simp_rw [hf]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hcoord : |raw S a t j| ≤ 1 := by
    change |a j + (1 - a j) * S (phase j t)| ≤ 1
    have hh := st.range (phase j t)
    rcases ha j with hs | hs <;> rw [hs] <;> exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hnorm {x : Space} (h : ∀ i, i ≠ j → x i = 0) : ‖x‖ = |x j| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Real.norm_eq_abs]
    · intro i _ hi
      rw [h i hi, norm_zero]; norm_num
  have hsign : |1 - a j| ≤ 2 := by rcases ha j with hs | hs <;> norm_num [hs]
  refine ⟨by linarith only [hsq, sq_nonneg |raw S a t j|],
    by linarith only [hsq, (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hcoord], ?_, ?_⟩
  · rw [hnorm (fun i hi => (hj i hi).2.1)]
    change |(1 - a j) * (S₁ (phase j t) * 3)| ≤ 12
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 : ℝ) * (2 * 3) := by gcongr <;> first | exact st.speed _ | norm_num
      _ = _ := by norm_num
  · rw [hnorm (fun i hi => (hj i hi).2.2)]
    change |(1 - a j) * (S₂ (phase j t) * 3 * 3)| ≤ 288
    rw [abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ (2 : ℝ) * (16 * 3 * 3) := by gcongr <;> first | exact st.accel _ | norm_num
      _ = _ := by norm_num

theorem direction_bounds : ∃ ν₁ ν₂, Direction (direction S a) ν₁ ν₂ :=
  normalize_direction (st.raw_first a) (st.raw_second a)
    (fun t => (st.raw_bounds ha t).1) (fun t => (st.raw_bounds ha t).2.2.1)
    (fun t => (st.raw_bounds ha t).2.2.2)

theorem center_bend {I : Set ℝ} {L r : ℝ}
    (hc : Convex ℝ I) (hI : ∀ q ∈ I, 0 ≤ q) (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1) :
    CanonicalBend I (center S a L r) (3000 / L) := by
  obtain ⟨ν₁, ν₂, h⟩ := st.direction_bounds ha
  have hs : StepBounds S S₁ S₂ := ⟨st.first, st.second, st.speed, st.accel,
    fun t ht => (st.low t ht.le).2⟩
  exact h.rescaled hs hc hI hL hr

/-- Every normal tube in the prescribed family is an embedding. -/
theorem center_embedding {I : Set ℝ} {L r ε : ℝ}
    (hc : Convex ℝ I) (hI : ∀ q ∈ I, 0 ≤ q) (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1)
    (hε : ε ≤ L / 1000000) :
    Topology.IsEmbedding
      (Bend.tube (I := I) (v := deriv (center S a L r)) (ε := ε) (center S a L r)) := by
  apply (st.center_bend ha hc hI hL hr).tube_embedding
  linarith only [scale_margin hL hε]

private theorem raw_pos (t : ℝ) : 0 < ‖raw S a t‖ := by
  have h := (st.raw_bounds ha t).1
  have h' : 1 ≤ ‖raw S a t‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith only [h])
  exact zero_lt_one.trans_le h'

/-- At least two coordinates of every center have magnitude at least q/√3. -/
theorem center_clearance (L r : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → q / Real.sqrt 3 ≤ |center S a L r q i| := by
  let t := r * S ((6 * L - q) / (2 * L))
  obtain ⟨j, hj⟩ := st.fixed_coords ha t
  refine ⟨j, fun i hi => ?_⟩
  have hx := st.raw_pos ha t
  have hb := (Real.le_sqrt hx.le (by norm_num : (0 : ℝ) ≤ 3)).mpr (st.raw_bounds ha t).2.1
  change q / Real.sqrt 3 ≤ |q * (‖raw S a t‖⁻¹ * raw S a t i)|
  rw [abs_mul, abs_mul, (hj i hi).1, abs_of_nonneg hq,
    abs_of_pos (inv_pos.mpr hx), mul_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hq hx hb

/-- The same avoidance of the old double axes holds for every offset
smaller than q/√3, without any normality requirement. -/
theorem tube_avoids_axes (L r : ℝ) {q : ℝ} (hq : 0 ≤ q) {n : Space}
    (hn : ‖n‖ < q / Real.sqrt 3) :
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → (center S a L r q + n) i ≠ 0 := by
  obtain ⟨j, hj⟩ := st.center_clearance ha L r hq
  refine ⟨j, fun i hi hzero => ?_⟩
  have he : center S a L r q i = -n i := eq_neg_of_add_eq_zero_left hzero
  have h := (PiLp.norm_apply_le n i).trans_lt (hn.trans_le (hj i hi))
  rw [he, abs_neg, Real.norm_eq_abs] at h
  exact h.false

private theorem raw_crossing (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < S₁ z)
    {t : ℝ} {i : Fin 3} (hz : raw S a t i = 0) :
    t ∈ Ioo (0 : ℝ) 1 ∧ 0 < raw₁ S₁ a t i := by
  change a i + (1 - a i) * S (phase i t) = 0 at hz
  have hs : a i = -1 := by
    rcases ha i with hn | hp
    · exact hn
    · rw [hp] at hz; norm_num at hz
  rw [hs] at hz
  have hp : phase i t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · by_contra! h
      rw [(st.low _ h).1] at hz; norm_num at hz
    · by_contra! h
      rw [(st.high _ h).1] at hz; norm_num at hz
  constructor
  · have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    have hi' : (0 : ℝ) ≤ i.val := by positivity
    obtain ⟨h1,h2⟩ := hp
    dsimp only [phase] at h1 h2
    constructor <;> linarith
  · change 0 < (1 - a i) * (S₁ (phase i t) * 3)
    rw [hs]
    have := hpos _ hp
    positivity

/-- On the final core every intersection with an individual coordinate plane
at positive radius is transverse. The needed step condition is positive
derivative throughout the open transition interval. -/
theorem center_crossing (hpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < S₁ z)
    {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (i : Fin 3) (hz : center S a L 1 q i = 0) :
    deriv (fun x => center S a L 1 x i) q < 0 := by
  let p : ℝ → ℝ := fun x => (6 * L - x) / (2 * L)
  let T : ℝ → ℝ := fun x => S (p x)
  let f : ℝ → ℝ := fun x => raw S a (T x) i
  let R : ℝ → ℝ := fun x => ‖raw S a (T x)‖
  have he : (fun x => center S a L 1 x i) = fun x => x * ((R x)⁻¹ * f x) := by
    funext x
    simp only [center, direction, one_mul, PiLp.smul_apply, smul_eq_mul]
    rfl
  have hr : 0 < R q := st.raw_pos ha (T q)
  have hzero : f q = 0 := by
    change (fun x => center S a L 1 x i) q = 0 at hz
    rw [he] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq.ne')).resolve_left
      (inv_ne_zero hr.ne')
  have hraw := st.raw_crossing ha hpos (i := i) (t := T q) hzero
  have hp : p q ∈ Ioo (0 : ℝ) 1 := by
    have h1 : 0 < S (p q) := hraw.1.1
    have h2 : S (p q) < 1 := hraw.1.2
    constructor
    · by_contra! h
      exact h1.ne (st.low _ h).1.symm
    · by_contra! h
      exact h2.ne (st.high _ h).1
  let d := S₁ (p q) * (-1 / (2 * L))
  have hd : d < 0 := mul_neg_of_pos_of_neg (hpos _ hp)
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hp' : HasDerivAt p (-1 / (2 * L)) q :=
    ((hasDerivAt_id' q).const_sub (6 * L)).div_const (2 * L)
  have hT : HasDerivAt T d q := (st.first _).comp q hp'
  have hcoord : HasDerivAt (fun t => raw S a t i) (raw₁ S₁ a (T q) i) (T q) :=
    (((st.first (phase i (T q))).comp (T q) (phase_deriv i (T q))).const_mul
      (1 - a i)).const_add (a i)
  have hf : HasDerivAt f (raw₁ S₁ a (T q) i * d) q := hcoord.comp q hT
  have hR : DifferentiableAt ℝ R q :=
    ((st.raw_first a (T q)).scomp q hT).differentiableAt.norm ℝ (norm_pos_iff.mp hr)
  have hder := (hasDerivAt_id' q).fun_mul ((hR.hasDerivAt.inv hr.ne').fun_mul hf)
  simp only [Pi.inv_apply] at hder
  rw [he, hder.deriv]
  simp only [hzero, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg hq (mul_neg_of_pos_of_neg (inv_pos.mpr hr)
    (mul_neg_of_pos_of_neg hraw.2 hd))

open scoped ContDiff

/-- Smooth dependence on the homotopy parameter and radius jointly. -/
theorem family_smooth (hS : ContDiff ℝ ∞ S) (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => center S a L z.1 z.2) := by
  have hH : ContDiff ℝ ∞ (raw S a) := by
    rw [contDiff_euclidean]
    intro i
    change ContDiff ℝ ∞ (fun t => a i + (1 - a i) * S (3 * t - i.val))
    fun_prop
  have hR := hH.norm ℝ fun t => norm_pos_iff.mp (st.raw_pos ha t)
  have hν : ContDiff ℝ ∞ (direction S a) :=
    (hR.inv fun t => (st.raw_pos ha t).ne').smul hH
  have hT : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.1 * S ((6 * L - z.2) / (2 * L))) := by
    fun_prop
  exact contDiff_snd.smul (hν.comp hT)

omit st ha in
private theorem sign_norm {x : Space} (hx : ∀ i : Fin 3, |x i| = 1) :
    ‖x‖ = Real.sqrt 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
  simp only [Real.norm_eq_abs, hx]
  norm_num

private theorem direction_zero (i : Fin 3) :
    direction S a 0 i = (Real.sqrt 3)⁻¹ * a i := by
  have h (j : Fin 3) : raw S a 0 j = a j := by
    change a j + (1 - a j) * S (phase j 0) = a j
    have hz : phase j 0 ≤ 0 := by
      dsimp only [phase]; rw [mul_zero]; exact sub_nonpos.mpr (by positivity)
    rw [(st.low _ hz).1, mul_zero, add_zero]
  have hn : ‖raw S a 0‖ = Real.sqrt 3 := by
    apply sign_norm
    intro j
    rw [h]
    rcases ha j with hs | hs <;> simp [hs]
  rw [direction, PiLp.smul_apply, smul_eq_mul, hn, h]

omit ha in
private theorem direction_one (a : Fin 3 → ℝ) (i : Fin 3) :
    direction S a 1 i = (Real.sqrt 3)⁻¹ := by
  have h (j : Fin 3) : raw S a 1 j = 1 := by
    change a j + (1 - a j) * S (phase j 1) = 1
    have hz : 1 ≤ phase j 1 := by
      have : (j.val : ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
      dsimp only [phase]; linarith
    rw [(st.high _ hz).1]; ring
  have hn : ‖raw S a 1‖ = Real.sqrt 3 := sign_norm fun j => by rw [h, abs_one]
  rw [direction, PiLp.smul_apply, smul_eq_mul, hn, h, mul_one]

theorem initial (L q : ℝ) (i : Fin 3) :
    center S a L 0 q i = q * ((Real.sqrt 3)⁻¹ * a i) := by
  rw [center, zero_mul, PiLp.smul_apply, smul_eq_mul, st.direction_zero ha]

theorem outer {L q : ℝ} (hL : 0 < L) (hq : 6 * L ≤ q) (r : ℝ) (i : Fin 3) :
    center S a L r q i = q * ((Real.sqrt 3)⁻¹ * a i) := by
  have h := st.low _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
    (show 0 ≤ 2 * L by positivity))
  rw [center, h.1, mul_zero, PiLp.smul_apply, smul_eq_mul, st.direction_zero ha]

omit ha in
theorem inner (a : Fin 3 → ℝ) {L q : ℝ} (hL : 0 < L) (hq : q ≤ 4 * L) (r : ℝ) :
    center S a L r q = q • direction S a r := by
  have hz : 1 ≤ (6 * L - q) / (2 * L) :=
    (one_le_div (by positivity)).mpr (by linarith)
  rw [center, (st.high _ hz).1, mul_one]

omit ha in
theorem final_inner (a : Fin 3 → ℝ) {L q : ℝ} (hL : 0 < L) (hq : q ≤ 4 * L) (i : Fin 3) :
    center S a L 1 q i = q / Real.sqrt 3 := by
  rw [st.inner a hL hq, PiLp.smul_apply, smul_eq_mul, st.direction_one, div_eq_mul_inv]

end

end Step

/-! ## A smooth step with positive interior derivative

Use a smooth function g in [0,1] supported on [0,1/2], positive on its
interior and one on [1/8,3/8]. If A and B are its first two primitives and
M=A(1/2), the step is (2/M)(B(t)-B(t-1/2)). Its second derivative is
bounded by 8. No quantitative estimate on the derivatives of g is needed. -/

namespace Cutoff

open scoped ContDiff
open Real

noncomputable section

private def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0 : ℝ)..t, f x

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty_iff_deriv]
  have h := primitive_deriv hf.continuous
  exact ⟨fun t => (h t).differentiableAt, by
    rw [show deriv (primitive f) = f from funext fun t => (h t).deriv]; exact hf⟩

private theorem linear_part {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {x y c : ℝ} (h : x ≤ y) (hc : ∀ z ∈ Ioo x y, g z = c) :
    f y - f x = c * (y - x) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨z,hz,hs⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rwa [hc z hz, eq_div_iff (sub_pos.mpr h).ne', eq_comm] at hs

private def bump (t : ℝ) := smoothTransition (8 * t) * smoothTransition (8 * (1 / 2 - t))

private theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  fun_prop

private theorem bump_range (t : ℝ) : bump t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), ?_⟩
  simpa only [bump, one_mul] using mul_le_mul (smoothTransition.le_one (8 * t))
    (smoothTransition.le_one (8 * (1 / 2 - t))) (smoothTransition.nonneg _) zero_le_one

private theorem bump_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < bump t := by
  exact mul_pos (smoothTransition.pos_of_pos (by linarith [ht.1]))
    (smoothTransition.pos_of_pos (by linarith [ht.2]))

private theorem bump_low {t : ℝ} (ht : t ≤ 0) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (by linarith : 8 * t ≤ 0), zero_mul]

private theorem bump_high {t : ℝ} (ht : 1 / 2 ≤ t) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (by linarith : 8 * (1 / 2 - t) ≤ 0), mul_zero]

private theorem bump_plateau (t : ℝ) (ht : t ∈ Ioo (1 / 8 : ℝ) (3 / 8)) : bump t = 1 := by
  rw [bump, smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 8 * t),
    smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 8 * (1 / 2 - t)), one_mul]

private def A := primitive bump
private def B := primitive A
private def M := A (1 / 2)

private theorem A_smooth : ContDiff ℝ ∞ A := primitive_smooth bump_smooth
private theorem B_smooth : ContDiff ℝ ∞ B := primitive_smooth A_smooth
private theorem A_deriv (t : ℝ) : HasDerivAt A (bump t) t := primitive_deriv bump_smooth.continuous t
private theorem B_deriv (t : ℝ) : HasDerivAt B (A t) t := primitive_deriv A_smooth.continuous t

private theorem A_zero : A 0 = 0 := intervalIntegral.integral_same

private theorem A_low {t : ℝ} (ht : t ≤ 0) : A t = 0 := by
  have h := linear_part A_deriv ht (c := 0) fun _ hz => bump_low hz.2.le
  linarith [A_zero]

private theorem A_high {t : ℝ} (ht : 1 / 2 ≤ t) : A t = M := by
  have h := linear_part A_deriv ht (c := 0) fun _ hz => bump_high hz.1.le
  exact sub_eq_zero.mp (by simpa only [M, zero_mul] using h)

private theorem A_mono : Monotone A :=
  monotone_of_deriv_nonneg (fun t => (A_deriv t).differentiableAt)
    fun t => by rw [(A_deriv t).deriv]; exact (bump_range t).1

private theorem A_strict : StrictMonoOn A (Icc (0 : ℝ) (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) A_smooth.continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(A_deriv t).deriv]
  exact bump_pos ht

private theorem A_range (t : ℝ) : A t ∈ Icc (0 : ℝ) M := by
  constructor
  · rcases le_total t 0 with h | h
    · rw [A_low h]
    · exact A_zero.ge.trans (A_mono h)
  · rcases le_total t (1 / 2) with h | h
    · exact A_mono h
    · exact (A_high h).le

private theorem M_lower : 1 / 4 ≤ M := by
  have h := linear_part A_deriv (by norm_num : (1 : ℝ) / 8 ≤ 3 / 8) bump_plateau
  linarith only [h, (A_range (1 / 8)).1, (A_range (3 / 8)).2]

private theorem M_pos : 0 < M := by linarith only [M_lower]

def S (t : ℝ) := 2 / M * (B t - B (t - 1 / 2))
def S₁ (t : ℝ) := 2 / M * (A t - A (t - 1 / 2))
def S₂ (t : ℝ) := 2 / M * (bump t - bump (t - 1 / 2))

theorem smooth : ContDiff ℝ ∞ S :=
  contDiff_const.mul (B_smooth.sub (B_smooth.comp (contDiff_id.sub contDiff_const)))

private theorem first (t : ℝ) : HasDerivAt S (S₁ t) t := by
  have h := (B_deriv (t - 1 / 2)).comp t ((hasDerivAt_id' t).sub_const (1 / 2))
  rw [mul_one] at h
  exact ((B_deriv t).fun_sub h).const_mul (2 / M)

private theorem second (t : ℝ) : HasDerivAt S₁ (S₂ t) t := by
  have h := (A_deriv (t - 1 / 2)).comp t ((hasDerivAt_id' t).sub_const (1 / 2))
  rw [mul_one] at h
  exact ((A_deriv t).fun_sub h).const_mul (2 / M)

private theorem speed_nonneg (t : ℝ) : 0 ≤ S₁ t :=
  mul_nonneg (div_nonneg (by norm_num) M_pos.le) (sub_nonneg.mpr (A_mono (by linarith)))

theorem speed_pos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < S₁ t := by
  apply mul_pos (div_pos (by norm_num) M_pos)
  apply sub_pos.mpr
  obtain ⟨h0, h1⟩ := ht
  rcases le_total t (1 / 2) with h | h
  · rw [A_low (by linarith : t - 1 / 2 ≤ 0), ← A_zero]
    exact A_strict (by constructor <;> norm_num) ⟨h0.le,h⟩ h0
  · rw [A_high h]
    exact A_strict (show t - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> linarith)
      (show 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) by constructor <;> norm_num) (by linarith)

private theorem speed (t : ℝ) : |S₁ t| ≤ 2 := by
  rw [abs_of_nonneg (speed_nonneg t), S₁, div_mul_eq_mul_div, div_le_iff₀ M_pos]
  linarith only [(A_range t).2, (A_range (t - 1 / 2)).1]

theorem accel (t : ℝ) : |S₂ t| ≤ 8 := by
  rw [S₂, abs_mul, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) M_pos),
    div_mul_eq_mul_div, div_le_iff₀ M_pos]
  obtain ⟨h0,h1⟩ := bump_range t
  obtain ⟨h2,h3⟩ := bump_range (t - 1 / 2)
  have h : |bump t - bump (t - 1 / 2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith only [h, M_lower]

private theorem low (t : ℝ) (ht : t ≤ 0) : S t = 0 ∧ S₁ t = 0 ∧ S₂ t = 0 := by
  have h : t - 1 / 2 ≤ 0 := by linarith
  have hB := linear_part B_deriv (by linarith : t - 1 / 2 ≤ t) (c := 0)
    fun _ hz => A_low (hz.2.le.trans ht)
  simp only [S, S₁, S₂, hB, A_low ht, A_low h, bump_low ht, bump_low h, zero_mul, sub_zero, mul_zero, and_self]

private theorem high (t : ℝ) (ht : 1 ≤ t) : S t = 1 ∧ S₁ t = 0 ∧ S₂ t = 0 := by
  have h : 1 / 2 ≤ t - 1 / 2 := by linarith
  have ht' : 1 / 2 ≤ t := by linarith
  have hB := linear_part B_deriv (by linarith : t - 1 / 2 ≤ t) (c := M)
    fun _ hz => A_high (h.trans hz.1.le)
  refine ⟨?_, by rw [S₁, A_high ht', A_high h, sub_self, mul_zero],
    by rw [S₂, bump_high ht', bump_high h, sub_self, mul_zero]⟩
  rw [S, hB]
  have := M_pos
  field_simp
  ring

private theorem step_range (t : ℝ) : S t ∈ Icc (0 : ℝ) 1 := by
  have hmono : Monotone S := monotone_of_deriv_nonneg (fun x => (first x).differentiableAt)
    fun x => by rw [(first x).deriv]; exact speed_nonneg x
  constructor
  · rcases le_total t 0 with ht | ht
    · exact (low t ht).1.ge
    · exact (low 0 le_rfl).1.ge.trans (hmono ht)
  · rcases le_total t 1 with ht | ht
    · exact (hmono ht).trans (high 1 le_rfl).1.le
    · exact (high t ht).1.le

theorem admissible : Step S S₁ S₂ :=
  ⟨first, second, speed, fun t => (accel t).trans (by norm_num), low, high, step_range⟩

end

end Cutoff

/-! ## Consequences with the explicit cutoff and no analytic hypotheses -/

/-- The sign-by-sign centerline in the construction. -/
noncomputable abbrev improved (a : Fin 3 → ℝ) (L r : ℝ) : ℝ → Step.Space :=
  Step.center Cutoff.S a L r

section Explicit

open scoped ContDiff

variable {a : Fin 3 → ℝ} {L r ε : ℝ} (ha : ∀ i, a i = -1 ∨ a i = 1)

include ha

theorem improved_smooth (L : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => improved a L z.1 z.2) :=
  Cutoff.admissible.family_smooth ha Cutoff.smooth L

theorem improved_bend (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1) :
    CanonicalBend (Ici 0) (improved a L r) (3000 / L) :=
  Cutoff.admissible.center_bend ha (convex_Ici _) (fun _ h => h) hL hr

/-- A single uniform separation bound valid for every sign pattern and
all positive scales, over the entire nonnegative ray. -/
theorem improved_separation (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1)
    (hε : ε ≤ L / 1000000) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {n m : Step.Space} (hn : ⟪n, deriv (improved a L r) s⟫ = 0) (hn' : ‖n‖ ≤ ε)
    (hm : ⟪m, deriv (improved a L r) t⟫ = 0) (hm' : ‖m‖ ≤ ε) :
    997 / 1000 * |t - s| ≤ ‖(improved a L r t + m) - (improved a L r s + n)‖ := by
  have b := improved_bend ha hL hr
  have hs' : s ∈ Ici (0 : ℝ) := hs
  have ht' : t ∈ Ici (0 : ℝ) := ht
  calc
    _ ≤ 997 / 1000 * ‖improved a L r t - improved a L r s‖ :=
      mul_le_mul_of_nonneg_left (b.chord hs' ht') (by norm_num)
    _ ≤ (1 - 3000 / L * ε) * ‖improved a L r t - improved a L r s‖ :=
      mul_le_mul_of_nonneg_right (scale_margin hL hε) (norm_nonneg _)
    _ ≤ _ := b.separation hs' ht' hn hn' hm hm'

theorem improved_embedding (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1) (hε : ε ≤ L / 1000000) :
    Topology.IsEmbedding (Bend.tube (I := Ici 0) (v := deriv (improved a L r))
      (ε := ε) (improved a L r)) :=
  Cutoff.admissible.center_embedding ha (convex_Ici _) (fun _ h => h) hL hr hε

theorem improved_differential (hL : 0 < L) (hr : r ∈ Icc (0 : ℝ) 1)
    (hε : ε ≤ L / 1000000) {q u : ℝ} (hq : 0 ≤ q) {n w : Step.Space}
    (hn : ‖n‖ ≤ ε)
    (htan : ⟪w, deriv (improved a L r) q⟫ + u * ⟪n, deriv (deriv (improved a L r)) q⟫ = 0)
    (hker : u • deriv (improved a L r) q + w = 0) : u = 0 ∧ w = 0 := by
  have hq' : q ∈ Ici (0 : ℝ) := hq
  exact (improved_bend ha hL hr).differential_injective hq' (uniqueDiffOn_Ici 0 q hq') hn
    (by linarith only [scale_margin hL hε]) htan hker

theorem improved_transverse {q : ℝ} (hL : 0 < L) (hq : 0 < q) (i : Fin 3)
    (hz : improved a L 1 q i = 0) :
    deriv (fun x => improved a L 1 x i) q < 0 :=
  Cutoff.admissible.center_crossing ha Cutoff.speed_pos hL hq i hz

end Explicit

end MarkedBend

#print axioms MarkedBend.remainder_of_acceleration
#print axioms MarkedBend.Bend.strict_nearest
#print axioms MarkedBend.Bend.normal_disks_injective
#print axioms MarkedBend.Bend.stationary_path
#print axioms MarkedBend.Step.tube_avoids_axes
#print axioms MarkedBend.improved_smooth
#print axioms MarkedBend.improved_separation
#print axioms MarkedBend.improved_embedding
#print axioms MarkedBend.improved_differential
#print axioms MarkedBend.improved_transverse
