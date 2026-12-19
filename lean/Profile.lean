import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Convex meridian interpolation and revolution

The radial parameter of the **source** disk is t. Its image has radius R(t)
and depth w(t) behind the pole. On a common interval [0,a], R(t)=t and
w(t) is smooth in t². The rim is at b, with a horizontal collar.

Smooth endpoint profiles are input data. The speed condition imposes no
sign on R' where w' is positive. In particular it does not prevent hitting
the axis again. We require positive interior radii at the endpoints, then
prove preservation, injectivity, smoothness and injectivity of the actual
Fréchet differential on the closed disk, including its pole and rim.
For the two-dimensional disk take E = EuclideanSpace ℝ (Fin 2).
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff

namespace MarkedProfile

structure Meridian where
  R : ℝ → ℝ
  w : ℝ → ℝ

/-- A velocity in lexicographically positive (depth, radius) order. -/
def Forward (dw dR : ℝ) : Prop := 0 ≤ dw ∧ (dw = 0 → 0 < dR)

/-- Pointwise data on a smooth extension across the two endpoints. -/
structure Regular (m : Meridian) (b : ℝ) : Prop where
  radius : ∀ t ∈ Icc 0 b, ContDiffAt ℝ ∞ m.R t
  depth : ∀ t ∈ Icc 0 b, ContDiffAt ℝ ∞ m.w t
  velocity : ∀ t ∈ Icc 0 b, Forward (deriv m.w t) (deriv m.R t)

/-- Both poles have depth zero in their own translating coordinates.
A flat extension through the rim is allowed. -/
structure Profile (m : Meridian) (a b : ℝ) : Prop extends Regular m b where
  inner : 0 < a
  outer : a < b
  pole : m.w 0 = 0
  polar : ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ 0 ∧
    ∀ t ∈ Icc 0 a, m.R t = t ∧ m.w t = φ (t ^ 2)
  bounds : ∀ t ∈ Ioo 0 b, m.R t ∈ Ioo 0 b
  collar : ∀ᶠ t in 𝓝 b, m.R t = t ∧ m.w t = m.w b

def mix (τ x y : ℝ) : ℝ := (1 - τ) * x + τ * y

def blend (τ : ℝ) (m n : Meridian) : Meridian where
  R := fun t => mix τ (m.R t) (n.R t)
  w := fun t => mix τ (m.w t) (n.w t)

variable {τ a b s t x y u v : ℝ} {m n : Meridian}

@[simp] lemma mix_self (τ x : ℝ) : mix τ x x = x := by unfold mix; ring

lemma mix_pos (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < mix τ x y := by
  rcases hτ.1.eq_or_lt with he | hp
  · simpa [mix, ← he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hτ.2) hx.le) (mul_pos hp hy)

lemma mix_mem (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) :
    mix τ x y ∈ Ioo 0 b := by
  refine ⟨mix_pos hτ hx.1 hy.1, ?_⟩
  have h := mix_pos hτ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
  unfold mix at h ⊢
  linarith

lemma Forward.mix (hx : Forward x u) (hy : Forward y v) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Forward (mix τ x y) (mix τ u v) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hτ.2) hx.1
  have h₂ := mul_nonneg hτ.1 hy.1
  refine ⟨add_nonneg h₁ h₂, ?_⟩
  intro hz
  rcases hτ.1.eq_or_lt with he | hp
  · simp [MarkedProfile.mix, ← he] at hz ⊢
    exact hx.2 hz
  rcases hτ.2.eq_or_lt with he | hq
  · simp [MarkedProfile.mix, he] at hz ⊢
    exact hy.2 hz
  unfold MarkedProfile.mix at hz
  apply mix_pos hτ
  · apply hx.2
    exact (mul_eq_zero.mp (show (1 - τ) * x = 0 by linarith)).resolve_left (sub_pos.mpr hq).ne'
  · apply hy.2
    exact (mul_eq_zero.mp (show τ * y = 0 by linarith)).resolve_left hp.ne'

lemma smooth_mix {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (fun z => mix τ (f z) (g z)) t :=
  (contDiffAt_const.mul hf).add (contDiffAt_const.mul hg)

lemma deriv_mix {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t) :
    deriv (fun z => mix τ (f z) (g z)) t = mix τ (deriv f t) (deriv g t) := by
  exact (((hf.differentiableAt (by simp)).hasDerivAt.const_mul (1 - τ)).add
    ((hg.differentiableAt (by simp)).hasDerivAt.const_mul τ)).deriv

theorem Regular.blend (hm : Regular m b) (hn : Regular n b) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Regular (blend τ m n) b := by
  refine ⟨fun t ht => smooth_mix (hm.radius t ht) (hn.radius t ht),
    fun t ht => smooth_mix (hm.depth t ht) (hn.depth t ht), ?_⟩
  intro t ht
  dsimp [MarkedProfile.blend]
  rw [deriv_mix (hm.depth t ht) (hn.depth t ht), deriv_mix (hm.radius t ht) (hn.radius t ht)]
  exact (hm.velocity t ht).mix (hn.velocity t ht) hτ

theorem Profile.blend (hm : Profile m a b) (hn : Profile n a b) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Profile (blend τ m n) a b := by
  refine ⟨hm.toRegular.blend hn.toRegular hτ, hm.inner, hm.outer, ?_, ?_,
    fun t ht => mix_mem hτ (hm.bounds t ht) (hn.bounds t ht), ?_⟩
  · simp [MarkedProfile.blend, hm.pole, hn.pole]
  · obtain ⟨φ, hφ, hp⟩ := hm.polar
    obtain ⟨ψ, hψ, hq⟩ := hn.polar
    refine ⟨fun z => mix τ (φ z) (ψ z), smooth_mix hφ hψ, ?_⟩
    intro t ht
    obtain ⟨hR, hw⟩ := hp t ht
    obtain ⟨hR', hw'⟩ := hq t ht
    simp [MarkedProfile.blend, hR, hw, hR', hw']
  · filter_upwards [hm.collar, hn.collar] with t ht ht'
    simp [MarkedProfile.blend, ht.1, ht.2, ht'.1, ht'.2]

theorem Regular.monotone (hm : Regular m b) : MonotoneOn m.w (Icc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (hm.depth t ht).continuousAt.continuousWithinAt
  · exact fun t ht => ((hm.depth t (interior_subset ht)).differentiableAt
      (by simp)).differentiableWithinAt
  · exact fun t ht => (hm.velocity t (interior_subset ht)).1

/-- If two depths agree, monotonicity makes the whole intervening interval
flat. Hence R' is strictly positive throughout its interior. -/
theorem Regular.order (hm : Regular m b) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b)
    (hlt : s < t) : m.w s < m.w t ∨ (m.w s = m.w t ∧ m.R s < m.R t) := by
  rcases (hm.monotone hs ht hlt.le).lt_or_eq with h | h
  · exact Or.inl h
  refine Or.inr ⟨h, ?_⟩
  have hsub : Icc s t ⊆ Icc 0 b := Icc_subset_Icc hs.1 ht.2
  have hmono : StrictMonoOn m.R (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun q hq => (hm.radius q (hsub hq)).continuousAt.continuousWithinAt
    intro q hq
    apply (hm.velocity q (hsub (interior_subset hq))).2
    have heq : m.w =ᶠ[𝓝 q] (fun _ => m.w s) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hq] with z hz
      exact le_antisymm ((hm.monotone (hsub hz) ht hz.2).trans_eq h.symm)
        (hm.monotone hs (hsub hz) hz.1)
    rw [heq.deriv_eq, deriv_const']
  exact hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

theorem Regular.injective (hm : Regular m b) :
    InjOn (fun t => (m.R t, m.w t)) (Icc 0 b) := by
  intro s hs t ht he
  obtain ⟨hR, hw⟩ := Prod.mk.inj he
  rcases lt_trichotomy s t with h | h | h
  · rcases hm.order hs ht h with h' | h'
    · exact (h'.ne hw).elim
    · exact (h'.2.ne hR).elim
  · exact h
  · rcases hm.order ht hs h with h' | h'
    · exact (h'.ne hw.symm).elim
    · exact (h'.2.ne hR.symm).elim

lemma Profile.radius_zero (hm : Profile m a b) : m.R 0 = 0 := by
  obtain ⟨_, _, hp⟩ := hm.polar
  exact (hp 0 ⟨le_rfl, hm.inner.le⟩).1

theorem Profile.radius_pos (hm : Profile m a b) (ht : t ∈ Ioc 0 b) : 0 < m.R t := by
  rcases ht.2.lt_or_eq with h | h
  · exact (hm.bounds t ⟨ht.1, h⟩).1
  rw [h, hm.collar.self_of_nhds.1]
  exact hm.inner.trans hm.outer

theorem Profile.depth_nonneg (hm : Profile m a b) (ht : t ∈ Icc 0 b) : 0 ≤ m.w t := by
  simpa [hm.pole] using hm.monotone (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- This quotient is only differentiated away from zero. -/
def scale (m : Meridian) (t : ℝ) : ℝ := m.R t / t

lemma Regular.scale_smooth (hm : Regular m b) (ht : t ∈ Ioc 0 b) :
    ContDiffAt ℝ ∞ (scale m) t :=
  (hm.radius t ⟨ht.1.le, ht.2⟩).div contDiffAt_id ht.1.ne'

lemma Regular.scale_deriv (hm : Regular m b) (ht : t ∈ Ioc 0 b) :
    deriv m.R t = deriv (scale m) t * t + scale m t := by
  have heq : m.R =ᶠ[𝓝 t] fun z => scale m z * z := by
    filter_upwards [lt_mem_nhds ht.1] with z hz
    exact (div_mul_cancel₀ (m.R z) (ne_of_gt hz)).symm
  rw [heq.deriv_eq, deriv_fun_mul ((hm.scale_smooth ht).differentiableAt (by simp))
    ((hasDerivAt_id' t).differentiableAt), deriv_id'', mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cartesian map of the disk. Even though scale m 0 = 0 by the division
convention, the first component is exactly the identity near the pole. -/
def revolve (m : Meridian) (p : E) : E × ℝ := (scale m ‖p‖ • p, m.w ‖p‖)

lemma radial_identity {p : E} (hr : m.R ‖p‖ = ‖p‖) : (revolve m p).1 = p := by
  by_cases h : p = 0
  · simp [h, revolve]
  simp [revolve, scale, hr, div_self (norm_ne_zero_iff.mpr h)]

theorem Profile.polar_chart (hm : Profile m a b) :
    ∃ φ : ℝ → ℝ, ContDiffAt ℝ ∞ φ 0 ∧
      (∀ p : E, ‖p‖ ≤ a → revolve m p = (p, φ (‖p‖ ^ 2))) ∧
      (revolve m =ᶠ[𝓝 (0 : E)] fun p => (p, φ (‖p‖ ^ 2))) := by
  obtain ⟨φ, hφ, hp⟩ := hm.polar
  have h : ∀ p : E, ‖p‖ ≤ a → revolve m p = (p, φ (‖p‖ ^ 2)) := by
    intro p hpa
    obtain ⟨hR, hw⟩ := hp ‖p‖ ⟨norm_nonneg _, hpa⟩
    exact Prod.ext (radial_identity hR) hw
  refine ⟨φ, hφ, h, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : E) hm.inner] with p hpa
  exact h p (mem_closedBall_zero_iff.mp hpa)

theorem Profile.rim_chart (hm : Profile m a b) {p : E} (hb : ‖p‖ = b) :
    revolve m =ᶠ[𝓝 p] fun q => (q, m.w b) := by
  have hc := hm.collar
  rw [← hb] at hc
  filter_upwards [(continuous_norm.continuousAt (x := p)).eventually hc] with q hq
  exact Prod.ext (radial_identity hq.1) (hq.2.trans (congrArg m.w hb))

theorem Profile.image_radius (hm : Profile m a b) {p : E} (hp : ‖p‖ ≤ b) :
    ‖(revolve m p).1‖ = m.R ‖p‖ := by
  by_cases h : p = 0
  · simp [h, revolve, hm.radius_zero]
  have hr := norm_pos_iff.mpr h
  have hR := hm.radius_pos ⟨hr, hp⟩
  change ‖(m.R ‖p‖ / ‖p‖) • p‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hr), div_mul_cancel₀ _ hr.ne']

theorem Profile.disk_injective (hm : Profile m a b) :
    InjOn (revolve m) (closedBall (0 : E) b) := by
  intro p hp q hq he
  have hp' := mem_closedBall_zero_iff.mp hp
  have hq' := mem_closedBall_zero_iff.mp hq
  have hR : m.R ‖p‖ = m.R ‖q‖ := by rw [← hm.image_radius hp', he, hm.image_radius hq']
  have hw : m.w ‖p‖ = m.w ‖q‖ := congrArg Prod.snd he
  have ht : ‖p‖ = ‖q‖ :=
    hm.injective ⟨norm_nonneg _, hp'⟩ ⟨norm_nonneg _, hq'⟩ (Prod.ext hR hw)
  by_cases h : q = 0
  · simpa [h] using ht
  have hr := norm_pos_iff.mpr h
  have hpos : 0 < scale m ‖q‖ := div_pos (hm.radius_pos ⟨hr, hq'⟩) hr
  have he' : scale m ‖p‖ • p = scale m ‖q‖ • q := congrArg Prod.fst he
  rw [ht] at he'
  exact (smul_right_inj hpos.ne').mp he'

theorem Profile.smooth (hm : Profile m a b) {p : E} (hp : ‖p‖ ≤ b) :
    ContDiffAt ℝ ∞ (revolve m) p := by
  by_cases h : p = 0
  · subst p
    obtain ⟨φ, hφ, _, he⟩ := hm.polar_chart (E := E)
    have hφ' : ContDiffAt ℝ ∞ φ (‖(0 : E)‖ ^ 2) := by simpa using hφ
    exact (contDiffAt_id.prodMk (hφ'.comp (f := fun x : E => ‖x‖ ^ 2) (0 : E) (contDiff_norm_sq ℝ).contDiffAt)).congr_of_eventuallyEq he
  have hd : ContDiffAt ℝ ∞ norm p := contDiffAt_norm ℝ h
  have hs := hm.scale_smooth ⟨norm_pos_iff.mpr h, hp⟩
  have hw := hm.depth ‖p‖ ⟨norm_nonneg _, hp⟩
  exact ((hs.comp p hd).smul contDiffAt_id).prodMk (hw.comp p hd)

/-- First-order behavior at the polar singularity of spherical coordinates.
The derivative in Cartesian coordinates is the horizontal inclusion. -/
theorem Profile.pole_deriv (hm : Profile m a b) (v : E) :
    fderiv ℝ (revolve m) (0 : E) v = (v, 0) := by
  obtain ⟨φ, hφ, _, he⟩ := hm.polar_chart (E := E)
  have hφ' : DifferentiableAt ℝ φ (‖(0 : E)‖ ^ 2) := by
    simpa using hφ.differentiableAt (by simp)
  have hsq : DifferentiableAt ℝ (fun p : E => ‖p‖ ^ 2) 0 :=
    (contDiff_norm_sq ℝ (n := 1)).contDiffAt.differentiableAt one_ne_zero
  have hi : DifferentiableAt ℝ (fun x : E => x) 0 := differentiableAt_id
  have hc := hφ'.comp (f := fun x : E => ‖x‖ ^ 2) (0 : E) hsq
  rw [he.fderiv_eq]
  change fderiv ℝ (fun p : E => (p, (φ ∘ fun x : E => ‖x‖ ^ 2) p)) (0 : E) v = _
  rw [hi.fderiv_prodMk hc, fderiv_comp (f := fun x : E => ‖x‖ ^ 2) _ hφ' hsq,
    fderiv_norm_sq_apply]
  simp

/-- The radial differential in Cartesian coordinates away from the pole. -/
theorem Regular.revolve_deriv (hm : Regular m b) {p : E} (h : p ≠ 0)
    (hp : ‖p‖ ≤ b) (v : E) :
    let d := fderiv ℝ (fun x : E => ‖x‖) p v
    fderiv ℝ (revolve m) p v =
      (scale m ‖p‖ • v + (deriv (scale m) ‖p‖ * d) • p, deriv m.w ‖p‖ * d) := by
  have hd : DifferentiableAt ℝ (fun x : E => ‖x‖) p :=
    (contDiffAt_norm ℝ (n := 1) h).differentiableAt one_ne_zero
  have hs := (hm.scale_smooth ⟨norm_pos_iff.mpr h, hp⟩).differentiableAt (by simp)
  have hw := (hm.depth ‖p‖ ⟨norm_nonneg _, hp⟩).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (scale m ∘ fun x : E => ‖x‖) p := hs.comp p hd
  have hi : DifferentiableAt ℝ (fun x : E => x) p := differentiableAt_id
  have hw' := hw.comp (f := fun x : E => ‖x‖) p hd
  change fderiv ℝ (fun q : E => (((scale m ∘ fun x : E => ‖x‖) • fun x : E => x) q,
    (m.w ∘ fun x : E => ‖x‖) q)) p v = _
  rw [(hc.smul hi).fderiv_prodMk hw', fderiv_smul hc hi,
    fderiv_comp (f := fun x : E => ‖x‖) p hs hd, fderiv_comp (f := fun x : E => ‖x‖) p hw hd]
  simp [mul_comm]

/-- The radial and angular directions remain independent. A vector in the
kernel has zero radial component d, since both w' d and R' d vanish.
It then vanishes by the strictly positive angular scale. -/
theorem Profile.full_rank (hm : Profile m a b) {p : E} (hp : ‖p‖ ≤ b) :
    Function.Injective (fderiv ℝ (revolve m) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_cases h : p = 0
  · subst p
    rw [hm.pole_deriv] at hv
    exact congrArg Prod.fst hv
  have hd : DifferentiableAt ℝ (fun x : E => ‖x‖) p :=
    (contDiffAt_norm ℝ (n := 1) h).differentiableAt one_ne_zero
  have ht : ‖p‖ ∈ Ioc 0 b := ⟨norm_pos_iff.mpr h, hp⟩
  let D := fderiv ℝ (fun x : E => ‖x‖) p
  rw [hm.revolve_deriv h hp] at hv
  have h₁ : scale m ‖p‖ • v + (deriv (scale m) ‖p‖ * D v) • p = 0 := congrArg Prod.fst hv
  have h₂ : deriv m.w ‖p‖ * D v = 0 := congrArg Prod.snd hv
  have h₃ : deriv m.R ‖p‖ * D v = 0 := by
    have hrad := congrArg D h₁
    have hid : D p = ‖p‖ := hd.fderiv_norm_self
    rw [map_add, map_smul, map_smul, hid, map_zero, smul_eq_mul, smul_eq_mul] at hrad
    rw [hm.scale_deriv ht]
    linarith only [hrad]
  have hz : D v = 0 := by
    by_contra hn
    have hR := (hm.velocity _ ⟨ht.1.le, ht.2⟩).2 ((mul_eq_zero.mp h₂).resolve_right hn)
    exact hR.ne' ((mul_eq_zero.mp h₃).resolve_right hn)
  have hpos : 0 < scale m ‖p‖ := div_pos (hm.radius_pos ht) ht.1
  rw [hz, mul_zero, zero_smul, add_zero] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left hpos.ne'

theorem Profile.closed_embedding [FiniteDimensional ℝ E] (hm : Profile m a b) :
    IsClosedEmbedding ((closedBall (0 : E) b).domRestrict (revolve m)) := by
  have hc : ContinuousOn (revolve m) (closedBall (0 : E) b) :=
    fun _ hp => (hm.smooth (mem_closedBall_zero_iff.mp hp)).continuousAt.continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
    (injOn_iff_injective.mp hm.disk_injective)

/-- In an orthonormal radial/angular/axial frame the polar columns are
(R',0,w') and (0,R,0), so this is the determinant of their Gram matrix.
The Cartesian rank theorem above also covers t=0. -/
theorem Profile.polar_gram_pos (hm : Profile m a b) (ht : t ∈ Ioc 0 b) :
    0 < (deriv m.R t ^ 2 + deriv m.w t ^ 2) * m.R t ^ 2 := by
  have hv := hm.velocity t ⟨ht.1.le, ht.2⟩
  refine mul_pos ?_ (sq_pos_of_pos (hm.radius_pos ht))
  rcases hv.1.eq_or_lt with hw | hw
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hv.2 hw.symm)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)

theorem revolve_blend (τ : ℝ) (m n : Meridian) (p : E) :
    revolve (blend τ m n) p = (1 - τ) • revolve m p + τ • revolve n p := by
  apply Prod.ext
  · change (mix τ (m.R ‖p‖) (n.R ‖p‖) / ‖p‖) • p =
      (1 - τ) • ((m.R ‖p‖ / ‖p‖) • p) + τ • ((n.R ‖p‖ / ‖p‖) • p)
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    unfold mix
    ring
  · rfl

/-- Joint smoothness in source and time, even at the pole and time endpoints. -/
theorem movie_smooth (hm : Profile m a b) (hn : Profile n a b)
    {p : E} (hp : ‖p‖ ≤ b) (τ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => revolve (blend z.1 m n) z.2) (τ,p) := by
  have hm' := (hm.smooth hp).comp (f := Prod.snd) (τ,p) contDiffAt_snd
  have hn' := (hn.smooth hp).comp (f := Prod.snd) (τ,p) contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun z : ℝ × E => 1 - z.1) (τ,p) :=
    contDiffAt_const.sub contDiffAt_fst
  simp_rw [revolve_blend]
  exact (ht.smul hm').add (contDiffAt_fst.smul hn')

/-- The complete interpolation statement on a compact disk. -/
theorem interpolation [FiniteDimensional ℝ E] (hm : Profile m a b) (hn : Profile n a b)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsClosedEmbedding ((closedBall (0 : E) b).domRestrict (revolve (blend τ m n))) ∧
    (∀ p : E, ‖p‖ ≤ b → ContDiffAt ℝ ∞ (revolve (blend τ m n)) p ∧
      Function.Injective (fderiv ℝ (revolve (blend τ m n)) p)) ∧
    (∀ v : E, fderiv ℝ (revolve (blend τ m n)) (0 : E) v = (v, 0)) := by
  have h := hm.blend hn hτ
  exact ⟨h.closed_embedding, fun _ hp => ⟨h.smooth hp, h.full_rank hp⟩, h.pole_deriv⟩

section Endpoints

variable {ψ : ℝ → ℝ} {r ρ η j : ℝ}

/-- Relative depth for the moving cutoff graph of height s. -/
def graph (ψ : ℝ → ℝ) (r s : ℝ) : Meridian where
  R := id
  w := fun t => s - s * ψ (t ^ 2 / r ^ 2)

/-- The graph cutoff may be extended constantly on the negative half-line. -/
structure Cutoff (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  decreasing : Antitone ψ
  plateau : ∀ z ≤ 1 / 4, ψ z = 1
  outside : ∀ z ≥ 1, ψ z = 0

lemma graph_flat (hψ : Cutoff ψ) (ha : 0 < a) (hr : 2 * a ≤ r) (ht : t ∈ Icc 0 a) :
    (graph ψ r s).w t = 0 := by
  have hq : t ^ 2 / r ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < r by linarith))).2
    have hl : 0 ≤ 2 * t := by linarith [ht.1]
    have hu : 2 * t ≤ r := by linarith [ht.2]
    linarith [(sq_le_sq₀ hl (hl.trans hu)).2 hu]
  simp [graph, hψ.plateau _ hq]

theorem graph_profile (hψ : Cutoff ψ) (ha : 0 < a) (hr : 2 * a ≤ r)
    (hb : r < b) (hs : 0 ≤ s) : Profile (graph ψ r s) a b := by
  have hq (t : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2 / r ^ 2) (2 * t / r ^ 2) t := by
    simpa using ((hasDerivAt_id' t).pow 2).div_const (r ^ 2)
  have hoff (t : ℝ) (ht : r < t) : (graph ψ r s).w t = s := by
    have hr' : 0 < r := by linarith
    have h : 1 ≤ t ^ 2 / r ^ 2 :=
      (one_le_div (sq_pos_of_pos hr')).2 ((sq_le_sq₀ hr'.le (hr'.le.trans ht.le)).2 ht.le)
    simp [graph, hψ.outside _ h]
  refine ⟨⟨fun _ _ => contDiffAt_id, ?_, ?_⟩, ha, by linarith,
    graph_flat hψ ha hr ⟨le_rfl, ha.le⟩,
    ⟨fun _ => 0, contDiffAt_const, fun _ ht => ⟨rfl, graph_flat hψ ha hr ht⟩⟩,
    fun _ ht => ht, ?_⟩
  · intro t _
    have hf : ContDiffAt ℝ ∞ (fun z : ℝ => z ^ 2 / r ^ 2) t :=
      (contDiffAt_id.pow 2).div_const _
    exact contDiffAt_const.sub (contDiffAt_const.mul (hψ.smooth.contDiffAt.comp t hf))
  · intro t ht
    have hd := (hψ.smooth.differentiable (by simp) (t ^ 2 / r ^ 2)).hasDerivAt
    have he : deriv (graph ψ r s).w t = -(s * (deriv ψ (t ^ 2 / r ^ 2) * (2 * t / r ^ 2))) :=
      (((hd.comp (h := fun z : ℝ => z ^ 2 / r ^ 2) t (hq t)).const_mul s).const_sub s).deriv
    refine ⟨?_, fun _ => by simp [graph]⟩
    rw [he]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs
      (mul_nonpos_of_nonpos_of_nonneg hψ.decreasing.deriv_nonpos
        (div_nonneg (mul_nonneg (by norm_num) ht.1) (sq_nonneg _))))
  · filter_upwards [lt_mem_nhds hb] with t ht
    exact ⟨rfl, (hoff _ ht).trans (hoff _ hb).symm⟩

/-- The spherical arc and its cutoff into the cylinder stay strictly
between axis and rim. This includes the taper at the back of the sphere. -/
lemma taper_bounds (hρ : 0 < ρ) (hb : ρ < b) (hη : η ∈ Ioo 0 b)
    (hw : x ∈ Ioo 0 (2 * ρ)) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mix τ (Real.sqrt (2 * ρ * x - x ^ 2)) η ∈ Ioo 0 b := by
  refine mix_mem hτ ⟨Real.sqrt_pos_of_pos ?_, ?_⟩ hη
  · linarith [mul_pos hw.1 (sub_pos.mpr hw.2)]
  · exact lt_of_le_of_lt (Real.sqrt_le_iff.mpr ⟨hρ.le, by linarith [sq_nonneg (ρ - x)]⟩) hb

/-- The cylinder reaches the elbow at parameter j. Before j we have a
sphere, a taper or a straight stem. After j the radial speed is nonnegative.
The piecewise smooth construction and reparametrization are not asserted. -/
structure RoundEnd (m : Meridian) (ρ η j b : ℝ) : Prop extends Regular m b where
  size : ρ ∈ Ioo 0 b
  width : η ∈ Ioo 0 b
  join : j ∈ Ioo 0 b
  cap : ∀ t ∈ Icc 0 (ρ / 4), m.R t = t ∧ m.w t = ρ - Real.sqrt (ρ ^ 2 - t ^ 2)
  before : ∀ t ∈ Ioo 0 j, m.R t = η ∨
    (m.w t ∈ Ioo 0 (2 * ρ) ∧ ∃ c ∈ Icc (0 : ℝ) 1,
      m.R t = mix c (Real.sqrt (2 * ρ * m.w t - m.w t ^ 2)) η)
  cylinder : m.R j = η
  elbow : ∀ t ∈ Icc j b, 0 ≤ deriv m.R t
  rim : ∀ᶠ t in 𝓝 b, m.R t = t ∧ m.w t = m.w b

theorem RoundEnd.bounds (hm : RoundEnd m ρ η j b) (ht : t ∈ Ioo 0 b) :
    m.R t ∈ Ioo 0 b := by
  rcases lt_or_ge t j with hj | hj
  · rcases hm.before _ ⟨ht.1, hj⟩ with he | ⟨hw, c, hc, he⟩
    · exact he.symm ▸ hm.width
    rw [he]
    exact taper_bounds hm.size.1 hm.size.2 hm.width hw hc
  have hsub : Icc j b ⊆ Icc 0 b := Icc_subset_Icc hm.join.1.le le_rfl
  have hmono : MonotoneOn m.R (Icc j b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun q hq => (hm.radius q (hsub hq)).continuousAt.continuousWithinAt
    · exact fun q hq => ((hm.radius q (hsub (interior_subset hq))).differentiableAt
        (by simp)).differentiableWithinAt
    · exact fun q hq => hm.elbow q (interior_subset hq)
  have hnear : ∀ᶠ y in 𝓝[<] b, t < y ∧ y < b ∧ m.R y = y := by
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds,
      hm.rim.filter_mono nhdsWithin_le_nhds] with y hy hty he
    exact ⟨hty, hy, he.1⟩
  obtain ⟨y, hty, hy, he⟩ := hnear.exists
  have hl := hmono (left_mem_Icc.mpr hm.join.2.le) ⟨hj, ht.2.le⟩ hj
  have hu := hmono ⟨hj, ht.2.le⟩ ⟨hj.trans hty.le, hy.le⟩ hty.le
  rw [hm.cylinder] at hl
  rw [he] at hu
  exact ⟨hm.width.1.trans_le hl, hu.trans_lt hy⟩

theorem RoundEnd.profile (hm : RoundEnd m ρ η j b) : Profile m (ρ / 4) b := by
  have hρ := hm.size.1
  have ha : 0 < ρ / 4 := by linarith
  refine ⟨hm.toRegular, ha, by linarith [hm.size.2], ?_,
    ⟨fun z => ρ - Real.sqrt (ρ ^ 2 - z), ?_, hm.cap⟩, fun _ => hm.bounds, hm.rim⟩
  · simpa [Real.sqrt_sq hρ.le] using (hm.cap _ ⟨le_rfl, ha.le⟩).2
  · have h : ContDiffAt ℝ ∞ (fun z => ρ ^ 2 - z) 0 := contDiffAt_const.sub contDiffAt_id
    exact contDiffAt_const.sub (h.sqrt (by simpa using (sq_pos_of_pos hρ).ne'))

/-- The actual short-cap formula used in the marked-triple estimate. -/
theorem blended_cap (hψ : Cutoff ψ) (hm : RoundEnd m ρ η j b)
    (hr : ρ ≤ 2 * r) (τ s : ℝ) {p : E} (hp : ‖p‖ ≤ ρ / 4) :
    revolve (blend τ (graph ψ r s) m) p =
      (p, τ * (ρ - Real.sqrt (ρ ^ 2 - ‖p‖ ^ 2))) := by
  have h := graph_flat (s := s) hψ hm.profile.inner (by linarith : 2 * (ρ / 4) ≤ r)
    ⟨norm_nonneg _, hp⟩
  obtain ⟨hR, hw⟩ := hm.cap _ ⟨norm_nonneg _, hp⟩
  apply Prod.ext
  · exact radial_identity (by simp [blend, graph, hR])
  · change mix τ ((graph ψ r s).w ‖p‖) (m.w ‖p‖) = _
    simp [h, hw, mix]

/-- Specialization to the actual 2-disk with graph cutoff radius r, source
rim b, and common polar parameter on [0,ρ/4]. The endpoint and all
intermediate times, including their boundary circles, are covered. -/
theorem graph_to_round (hψ : Cutoff ψ) (hm : RoundEnd m ρ η j b)
    (hr : ρ ≤ 2 * r) (hb : r < b) (hs : 0 ≤ s) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let F := fun (u : ℝ) (p : EuclideanSpace ℝ (Fin 2)) => revolve (blend u (graph ψ r s) m) p
    IsClosedEmbedding ((closedBall 0 b).domRestrict (F τ)) ∧
    (∀ p, ‖p‖ ≤ b → ContDiffAt ℝ ∞ (fun z => F z.1 z.2) (τ, p) ∧
      Function.Injective (fderiv ℝ (F τ) p)) ∧
    (∀ v, fderiv ℝ (F τ) 0 v = (v, 0)) ∧
    (∀ p, ‖p‖ ≤ ρ / 4 → F τ p = (p, τ * (ρ - Real.sqrt (ρ ^ 2 - ‖p‖ ^ 2)))) := by
  have hg := graph_profile hψ hm.profile.inner (by linarith : 2 * (ρ / 4) ≤ r) hb hs
  have h := hg.blend hm.profile hτ
  exact ⟨h.closed_embedding, fun _ hp => ⟨movie_smooth hg hm.profile hp τ, h.full_rank hp⟩,
    h.pole_deriv, fun _ hp => blended_cap hψ hm hr τ s hp⟩

end Endpoints

/-! ### Testing a weaker assertion

Even with both collars and a nonnegative radius, removing strict interior
positivity can collapse a whole circle. This example respects the speed
condition everywhere. It violates the endpoint assumption used above.
-/
namespace Pinch
open Real

def exampleArc : Meridian where
  R := fun t => t * smoothTransition (4 * (t - 1) ^ 2)
  w := fun t => 4 - (4 - t ^ 2) * (1 - smoothTransition (5 * t - 8))

lemma radius_id (ht : t ≤ 1 / 2 ∨ 3 / 2 ≤ t) : exampleArc.R t = t := by
  have h : 1 ≤ 4 * (t - 1) ^ 2 := by
    rcases ht with ht | ht
    · nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith [sq_nonneg (t - 3 / 2)]
  simp [exampleArc, smoothTransition.one_of_one_le h]

lemma early (ht : t < 8 / 5) : exampleArc.w t = t ^ 2 := by
  simp [exampleArc, smoothTransition.zero_of_nonpos (by linarith : 5 * t - 8 ≤ 0)]

lemma late (ht : 9 / 5 < t) : exampleArc.w t = 4 := by
  simp [exampleArc, smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 * t - 8)]

lemma bounds (ht : t ∈ Ioo (0 : ℝ) 2) : 0 ≤ exampleArc.R t ∧ exampleArc.R t < 2 :=
  ⟨mul_nonneg ht.1.le (smoothTransition.nonneg _),
    (mul_le_of_le_one_right ht.1.le (smoothTransition.le_one _)).trans_lt ht.2⟩

lemma collars : (∀ t ∈ Icc (0 : ℝ) (1 / 2), exampleArc.R t = t ∧ exampleArc.w t = t ^ 2) ∧
    (∀ᶠ t in 𝓝 (2 : ℝ), exampleArc.R t = t ∧ exampleArc.w t = 4) := by
  refine ⟨fun t ht => ⟨radius_id (.inl ht.2), early (by linarith [ht.2])⟩, ?_⟩
  filter_upwards [lt_mem_nhds (show (9 : ℝ) / 5 < 2 by norm_num)] with t ht
  exact ⟨radius_id (.inr (by linarith)), late ht⟩

lemma increasing : MonotoneOn exampleArc.w (Icc 0 2) := by
  intro s hs t ht h
  have hsq := (sq_le_sq₀ hs.1 ht.1).2 h
  have hn : 0 ≤ 4 - t ^ 2 := by nlinarith [ht.2, ht.1]
  exact sub_le_sub_left (mul_le_mul (sub_le_sub_left hsq 4)
    (sub_le_sub_left (smoothTransition.monotone (by linarith : 5 * s - 8 ≤ 5 * t - 8)) 1)
    (sub_nonneg.mpr (smoothTransition.le_one _)) (by linarith)) 4

theorem regular : Regular exampleArc 2 := by
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    have h : ContDiffAt ℝ ∞ (fun x : ℝ => 4 * (x - 1) ^ 2) t := by fun_prop
    exact contDiffAt_id.mul (hS.contDiffAt.comp t h)
  · intro t _
    have h : ContDiffAt ℝ ∞ (fun x : ℝ => 5 * x - 8) t := by fun_prop
    exact contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul
      (contDiffAt_const.sub (hS.contDiffAt.comp t h)))
  intro t ht
  have hr : t < 1 / 2 ∨ 3 / 2 < t → deriv exampleArc.R t = 1 := by
    intro h
    have he : exampleArc.R =ᶠ[𝓝 t] id := by
      rcases h with h | h
      · filter_upwards [gt_mem_nhds h] with u hu using radius_id (.inl hu.le)
      · filter_upwards [lt_mem_nhds h] with u hu using radius_id (.inr hu.le)
    rw [he.deriv_eq, deriv_id]
  rcases lt_or_ge t (8 / 5) with h | h
  · have he : exampleArc.w =ᶠ[𝓝 t] fun z => z ^ 2 := by
      filter_upwards [gt_mem_nhds h] with u hu using early hu
    have hd : deriv exampleArc.w t = 2 * t := by
      rw [he.deriv_eq]
      simp
    rw [hd]
    refine ⟨by linarith [ht.1], fun hz => ?_⟩
    rw [hr (.inl (by linarith))]
    exact zero_lt_one
  refine ⟨?_, fun _ => by rw [hr (.inr (by linarith))]; exact zero_lt_one⟩
  rcases ht.2.lt_or_eq with h' | h'
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith : 0 < t) h')]
    exact increasing.derivWithin_nonneg
  · subst t
    have he : exampleArc.w =ᶠ[𝓝 (2 : ℝ)] fun _ => 4 :=
      collars.2.mono fun _ hq => hq.2
    rw [he.deriv_eq, deriv_const']

/-- Despite regularity and injectivity of the meridian, opposite unit
vectors give distinct source points mapping to the same point on the axis. -/
theorem collapse (p : E) (hp : ‖p‖ = 1) :
    InjOn (fun t => (exampleArc.R t, exampleArc.w t)) (Icc 0 2) ∧
    ¬ InjOn (revolve exampleArc) (closedBall (0 : E) 2) := by
  refine ⟨regular.injective, ?_⟩
  intro hi
  have he : revolve exampleArc p = revolve exampleArc (-p) := by
    simp [revolve, norm_neg, hp, scale, exampleArc]
  have hf := hi (mem_closedBall_zero_iff.mpr (by rw [hp]; norm_num))
    (mem_closedBall_zero_iff.mpr (by rw [norm_neg, hp]; norm_num)) he
  have hv : (2 : ℝ) • p = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hf
  have hz : p = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  simp [hz] at hp

end Pinch
end MarkedProfile
end

#print axioms MarkedProfile.Regular.order
#print axioms MarkedProfile.interpolation
#print axioms MarkedProfile.movie_smooth
#print axioms MarkedProfile.graph_profile
#print axioms MarkedProfile.RoundEnd.profile
#print axioms MarkedProfile.blended_cap
#print axioms MarkedProfile.graph_to_round
#print axioms MarkedProfile.Pinch.collapse
