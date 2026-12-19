import Round

/-!
# Shrinking the initial bubble while keeping the exterior fixed

Use signed axial coordinate q along an arbitrary unit vector v, with origin
at the marked triple.  The auxiliary map `carry` acts on the ambient vector
space.  Only its restriction to the local finger is used.  The actual map
`patch` leaves every point outside the ball fixed.

The normal multiplier is evaluated at the *new* station.  The cylinder is
thus of constant reduced width through the fixed inner station `lo`, even
when the reduction factor is very small.  The full spherical cap, rear
splice and cylinder are described using `MarkedBendBridge.rearRadius`.
-/

noncomputable section
namespace MarkedTaper
open Set Filter MarkedBendBridge MarkedTips
open scoped Topology ContDiff RealInnerProductSpace

structure Window where
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo < hi

structure Fits (w : Window) (a η R : ℝ) : Prop where
  size : 0 < a
  neck : 0 < η
  thin : η ≤ a / 100
  inside : a < R
  low : cylinder a η < w.lo
  high : w.hi ^ 2 + η ^ 2 < R ^ 2

variable {a η R k κ q r t L : ℝ} {v X Y n : E} {w : Window}

namespace Window

def gain (w : Window) (k q : ℝ) : ℝ :=
  k + (1 - k) * MarkedRound.step w.lo w.hi q

def z (w : Window) (k q : ℝ) : ℝ := q * w.gain k q

theorem gain_smooth (w : Window) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => w.gain x.1 x.2) :=
  contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul
    ((MarkedRound.step_smooth _ _).comp contDiff_snd))

theorem gain_slice (w : Window) (k : ℝ) : ContDiff ℝ ∞ (w.gain k) :=
  w.gain_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem gain_bounds (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (q : ℝ) :
    w.gain k q ∈ Icc k 1 := by
  have h := MarkedRound.step_range w.lo w.hi q
  have hn := sub_nonneg.mpr hk.2
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn h.1),
    by unfold gain; linarith only [mul_le_of_le_one_right hn h.2]⟩

theorem gain_pos (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (q : ℝ) :
    0 < w.gain k q := hk.1.trans_le (w.gain_bounds hk q).1

theorem gain_mono (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) :
    Monotone (w.gain k) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (MarkedRound.step_monotone w.ordered h) (sub_nonneg.mpr hk.2))

theorem gain_low (hq : q ≤ w.lo) (k : ℝ) : w.gain k q = k := by
  have h : MarkedRound.step w.lo w.hi q = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr w.ordered.le))
  simp [gain, h]

theorem gain_high (hq : w.hi ≤ q) (k : ℝ) : w.gain k q = 1 := by
  have h : MarkedRound.step w.lo w.hi q = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr w.ordered)).mpr (sub_le_sub_right hq w.lo))
  rw [gain, h, mul_one, add_sub_cancel]

theorem z_smooth (w : Window) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => w.z x.1 x.2) := contDiff_snd.mul w.gain_smooth

theorem z_slice (w : Window) (k : ℝ) : ContDiff ℝ ∞ (w.z k) :=
  contDiff_id.mul (w.gain_slice k)

theorem z_low (hq : q ≤ w.lo) (k : ℝ) : w.z k q = k * q := by
  rw [z, gain_low hq, mul_comm]

theorem z_high (hq : w.hi ≤ q) (k : ℝ) : w.z k q = q := by
  rw [z, gain_high hq, mul_one]

theorem speed (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (q : ℝ) :
    k ≤ deriv (w.z k) q := by
  rcases lt_or_ge q 0 with h | h
  · have he : w.z k =ᶠ[𝓝 q] fun x => k * x := by
      filter_upwards [Iio_mem_nhds (h.trans w.positive)] with u hu
      exact z_low (le_of_lt hu) k
    rw [he.deriv_eq, ((hasDerivAt_id' q).const_mul k).deriv, mul_one]
  have hd := ((w.gain_slice k).differentiable (by simp) q).hasDerivAt
  have he : deriv (w.z k) q = w.gain k q + q * deriv (w.gain k) q := by
    simpa only [one_mul] using! ((hasDerivAt_id' q).mul hd).deriv
  rw [he]
  exact (w.gain_bounds hk q).1.trans
    (le_add_of_nonneg_right (mul_nonneg h (w.gain_mono hk).deriv_nonneg))

theorem strict (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) : StrictMono (w.z k) :=
  strictMono_of_deriv_pos fun q => hk.1.trans_le (w.speed hk q)

theorem onto (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) : Function.Surjective (w.z k) := by
  intro r
  rcases le_or_gt r (k * w.lo) with h | h
  · have h' : r / k ≤ w.lo := (div_le_iff₀ hk.1).mpr (by rwa [mul_comm w.lo])
    exact ⟨r / k, by rw [z_low h', mul_div_cancel₀ _ hk.1.ne']⟩
  rcases le_or_gt w.hi r with h' | h'
  · exact ⟨r, z_high h' k⟩
  have hmem : r ∈ Icc (w.z k w.lo) (w.z k w.hi) := by
    rw [z_low le_rfl, z_high le_rfl]
    exact ⟨h.le,h'.le⟩
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc w.ordered.le
    (w.z_slice k).continuous.continuousOn hmem
  exact ⟨q,hq⟩

theorem coverage (hk : k ∈ Ioc (0 : ℝ) 1) (hq : q ≤ w.lo) :
    BijOn (w.z k) (Ici q) (Ici (k * q)) := by
  rw [← z_low hq k]
  refine ⟨fun _ h => (w.strict hk).monotone h, (w.strict hk).injective.injOn, ?_⟩
  intro r hr
  obtain ⟨u,rfl⟩ := w.onto hk r
  exact ⟨u,(w.strict hk).le_iff_le.mp hr,rfl⟩

theorem inner (hk : k ∈ Ioc (0 : ℝ) 1) (hq : q ≤ w.lo) : w.z k q ≤ w.lo :=
  ((w.strict hk).monotone hq).trans (by
    rw [z_low le_rfl]
    exact mul_le_of_le_one_left w.positive.le hk.2)

def unz (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) : ℝ → ℝ :=
  ((w.strict hk).orderIsoOfSurjective _ (w.onto hk)).symm

theorem unz_z (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (q : ℝ) :
    w.unz hk (w.z k q) = q :=
  ((w.strict hk).orderIsoOfSurjective _ (w.onto hk)).symm_apply_apply q

theorem z_unz (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (r : ℝ) :
    w.z k (w.unz hk r) = r :=
  ((w.strict hk).orderIsoOfSurjective _ (w.onto hk)).apply_symm_apply r

theorem unz_smooth (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (w.unz hk) := by
  let f := ((w.strict hk).orderIsoOfSurjective _ (w.onto hk)).toHomeomorph
  exact f.contDiff_symm_deriv (f' := deriv (w.z k))
    (fun q => (hk.1.trans_le (w.speed hk q)).ne')
    (fun q => ((w.z_slice k).differentiable (by simp) q).hasDerivAt) (w.z_slice k)

end Window

def ax (v X : E) : ℝ := ⟪X,v⟫
def normal (v X : E) : E := X - ax v X • v

theorem split_ax (v X : E) : ax v X • v + normal v X = X := add_sub_cancel _ _

theorem ax_smooth (v : E) : ContDiff ℝ ∞ (ax v) :=
  contDiff_id.inner ℝ contDiff_const

theorem normal_smooth (v : E) : ContDiff ℝ ∞ (normal v) :=
  contDiff_id.sub ((ax_smooth v).smul contDiff_const)

theorem normal_perp (hv : ‖v‖ = 1) (X : E) : ⟪normal v X,v⟫ = 0 := by
  simp [normal, ax, inner_sub_left, real_inner_smul_left, hv]

theorem ax_eq (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (q : ℝ) :
    ax v (q • v + n) = q := by
  simp [ax, inner_add_left, real_inner_smul_left, hn, hv]

theorem normal_eq (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (q : ℝ) :
    normal v (q • v + n) = n := by
  rw [normal,ax_eq hv hn,add_sub_cancel_left]

theorem length_eq (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (q : ℝ) :
    ‖q • v + n‖ ^ 2 = q ^ 2 + ‖n‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_comm, inner_smul_right, hn]
  ring

theorem split_length (hv : ‖v‖ = 1) (X : E) :
    ‖X‖ ^ 2 = ax v X ^ 2 + ‖normal v X‖ ^ 2 :=
  (congrArg (fun Y : E => ‖Y‖ ^ 2) (split_ax v X).symm).trans
    (length_eq hv (normal_perp hv X) _)

namespace Window

def carry (w : Window) (v : E) (k : ℝ) (X : E) : E :=
  w.z k (ax v X) • v + w.gain k (w.z k (ax v X)) • normal v X

theorem carry_smooth (w : Window) (v : E) :
    ContDiff ℝ ∞ (fun x : ℝ × E => w.carry v x.1 x.2) := by
  have hz := w.z_smooth.comp (contDiff_fst.prodMk ((ax_smooth v).comp
    (contDiff_snd (E := ℝ))))
  exact (hz.smul contDiff_const).add
    ((w.gain_smooth.comp (contDiff_fst.prodMk hz)).smul ((normal_smooth v).comp contDiff_snd))

theorem carry_slice (w : Window) (v : E) (k : ℝ) :
    ContDiff ℝ ∞ (w.carry v k) := by
  have hz := (w.z_slice k).comp (ax_smooth v)
  exact (hz.smul (contDiff_const (c := v))).add
    (((w.gain_slice k).comp hz).smul (normal_smooth v))

theorem carry_ax (w : Window) (hv : ‖v‖ = 1) (k : ℝ) (X : E) :
    ax v (w.carry v k X) = w.z k (ax v X) :=
  ax_eq hv (by rw [real_inner_smul_left, normal_perp hv, mul_zero]) _

theorem carry_normal (w : Window) (hv : ‖v‖ = 1) (k : ℝ) (X : E) :
    normal v (w.carry v k X) = w.gain k (w.z k (ax v X)) • normal v X :=
  normal_eq hv (by rw [real_inner_smul_left, normal_perp hv, mul_zero]) _

theorem carry_low (hk : k ∈ Ioc (0 : ℝ) 1) (hq : ax v X ≤ w.lo) :
    w.carry v k X = k • X := by
  rw [carry, gain_low (inner hk hq), z_low hq, mul_smul, ← smul_add, split_ax]

theorem carry_high (hq : w.hi ≤ ax v X) (k : ℝ) : w.carry v k X = X := by
  rw [carry, z_high hq, gain_high hq, one_smul, split_ax]

theorem carry_one (w : Window) (v X : E) : w.carry v 1 X = X := by
  simpa [carry,z,gain] using split_ax v X

def undo (w : Window) (v : E) (hk : k ∈ Ioc (0 : ℝ) 1) (Y : E) : E :=
  w.unz hk (ax v Y) • v + (w.gain k (ax v Y))⁻¹ • normal v Y

theorem undo_smooth (w : Window) (v : E) (hk : k ∈ Ioc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (w.undo v hk) :=
  (((w.unz_smooth hk).comp (ax_smooth v)).smul contDiff_const).add
    ((((w.gain_slice k).comp (ax_smooth v)).inv fun _ => (w.gain_pos hk _).ne').smul
      (normal_smooth v))

theorem left (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    Function.LeftInverse (w.undo v hk) (w.carry v k) := by
  intro X
  rw [undo, carry_ax w hv, carry_normal w hv, unz_z, inv_smul_smul₀ (w.gain_pos hk _).ne',
    split_ax]

theorem right (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    Function.RightInverse (w.undo v hk) (w.carry v k) := by
  intro Y
  have hn : ⟪(w.gain k (ax v Y))⁻¹ • normal v Y,v⟫ = 0 := by
    rw [real_inner_smul_left, normal_perp hv, mul_zero]
  rw [carry, undo, ax_eq hv hn, normal_eq hv hn, z_unz,
    smul_inv_smul₀ (w.gain_pos hk _).ne', split_ax]

theorem homeomorph (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    IsHomeomorph (w.carry v k) :=
  isHomeomorph_iff_exists_inverse.mpr ⟨(w.carry_slice v k).continuous, w.undo v hk,
    w.left hv hk, w.right hv hk, (w.undo_smooth v hk).continuous⟩

theorem rank (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) (X : E) :
    Function.Injective (fderiv ℝ (w.carry v k) X) := by
  have he : w.undo v hk ∘ w.carry v k = id := funext (w.left hv hk)
  have hd := fderiv_comp X ((w.undo_smooth v hk).differentiable (by simp) (w.carry v k X))
    ((w.carry_slice v k).differentiable (by simp) X)
  rw [he, fderiv_id] at hd
  exact Function.LeftInverse.injective (f := ⇑(fderiv ℝ (w.carry v k) X))
    (g := ⇑(fderiv ℝ (w.undo v hk) (w.carry v k X))) fun Y =>
      DFunLike.congr_fun hd.symm Y

theorem carry_avoid (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) (hX : X ≠ 0) :
    w.carry v k X ≠ 0 := by
  have h0 : w.carry v k 0 = 0 := by simp [carry,z,normal,ax]
  exact ((w.left hv hk).injective.ne hX).trans_eq h0

end Window

/-! ## The entire cylindrical family, including the two collars -/

namespace Window

def width (w : Window) (k η r : ℝ) : ℝ := η * w.gain k r

theorem width_smooth (w : Window) (η : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => w.width x.1 η x.2) :=
  contDiff_const.mul w.gain_smooth

theorem width_bounds (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) (r : ℝ) :
    w.width k η r ∈ Icc (k * η) η := by
  rw [width, mul_comm k]
  exact ⟨mul_le_mul_of_nonneg_left (w.gain_bounds hk r).1 hη.le,
    mul_le_of_le_one_right hη.le (w.gain_bounds hk r).2⟩

theorem width_pos (w : Window) (hk : k ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) (r : ℝ) :
    0 < w.width k η r := mul_pos hη (w.gain_pos hk r)

theorem width_inner (hr : r ≤ w.lo) (k η : ℝ) : w.width k η r = k * η := by
  rw [width, gain_low hr, mul_comm]

theorem width_outer (hr : w.hi ≤ r) (k η : ℝ) : w.width k η r = η := by
  rw [width, gain_high hr, mul_one]

def circle (w : Window) (v : E) (k η : ℝ) (p : ℝ × E) : E :=
  w.z k p.1 • v + w.width k η (w.z k p.1) • p.2

theorem circle_smooth (w : Window) (v : E) (η : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ × E => w.circle v x.1 η x.2) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ × E => w.z x.1 x.2.1) :=
    w.z_smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact (h.smul (contDiff_const (c := v))).add
    (((w.width_smooth η).comp (contDiff_fst.prodMk h)).smul contDiff_snd.snd)

theorem circle_eq (w : Window) (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (k η q : ℝ) :
    w.circle v k η (q,n) = w.carry v k (q • v + η • n) := by
  have he : ⟪η • n,v⟫ = 0 := by rw [real_inner_smul_left,hn,mul_zero]
  rw [carry, ax_eq hv he, normal_eq hv he, circle, width, mul_comm η, mul_smul]

theorem circle_injective (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1)
    (hη : 0 < η) :
    InjOn (w.circle v k η) {p : ℝ × E | ⟪p.2,v⟫ = 0 ∧ ‖p.2‖ = 1} := by
  rintro ⟨q,n⟩ ⟨hn,_⟩ ⟨u,m⟩ ⟨hm,_⟩ he
  rw [circle_eq w hv hn, circle_eq w hv hm] at he
  have he' := (w.left hv hk).injective he
  have hq := congrArg (ax v) he'
  rw [ax_eq hv (by rw [real_inner_smul_left,hn,mul_zero]),
    ax_eq hv (by rw [real_inner_smul_left,hm,mul_zero])] at hq
  subst u
  exact Prod.ext rfl (smul_right_injective E hη.ne' (add_left_cancel he'))

theorem circle_norm (w : Window) (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (hn' : ‖n‖ = 1)
    (k η q : ℝ) :
    ‖w.circle v k η (q,n)‖ ^ 2 = (w.z k q) ^ 2 + (w.width k η (w.z k q)) ^ 2 := by
  dsimp only [circle]
  rw [length_eq hv (by rw [real_inner_smul_left,hn,mul_zero]),
    norm_smul, hn', mul_one, Real.norm_eq_abs, sq_abs]

/-- The squared distance from the triple strictly increases along every
material generator of the cylinder, even through the taper. -/
theorem outward (w : Window) (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (hn' : ‖n‖ = 1)
    (hk : k ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) (hq : 0 < q) :
    0 < deriv (fun u => ‖w.circle v k η (u,n)‖ ^ 2) q := by
  let b := fun u => w.width k η (w.z k u)
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul ((w.gain_slice k).comp (w.z_slice k))
  have hm : Monotone b := fun _ _ h => mul_le_mul_of_nonneg_left
    (w.gain_mono hk ((w.strict hk).monotone h)) hη.le
  have hz := ((w.z_slice k).differentiable (by simp) q).hasDerivAt
  have hd := (hb.differentiable (by simp) q).hasDerivAt
  have he : (fun u => ‖w.circle v k η (u,n)‖ ^ 2) =
      fun u => (w.z k u) ^ 2 + b u ^ 2 := funext (w.circle_norm hv hn hn' k η)
  rw [he]
  have h1 : 0 < w.z k q := mul_pos hq (w.gain_pos hk q)
  have h2 : 0 < deriv (w.z k) q := hk.1.trans_le (w.speed hk q)
  have h3 : 0 < b q := w.width_pos hk hη _
  have h4 : 0 ≤ deriv b q := hm.deriv_nonneg
  convert_to 0 < (2 : ℝ) * w.z k q * deriv (w.z k) q + 2 * b q * deriv b q
  · simpa using! ((hz.pow 2).add (hd.pow 2)).deriv
  positivity

theorem cylinder_bound (w : Window) (hv : ‖v‖ = 1) (hn : ⟪n,v⟫ = 0) (hn' : ‖n‖ = 1)
    (hk : k ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) (hq : q ∈ Icc 0 w.hi) :
    ‖w.circle v k η (q,n)‖ ^ 2 ≤ w.hi ^ 2 + η ^ 2 := by
  have h0 : 0 ≤ w.z k q := mul_nonneg hq.1 (w.gain_pos hk _).le
  have h1 := (w.strict hk).monotone hq.2
  rw [z_high le_rfl] at h1
  rw [circle_norm w hv hn hn']
  exact add_le_add ((sq_le_sq₀ h0 (h0.trans h1)).mpr h1)
    ((sq_le_sq₀ (w.width_pos hk hη _).le hη.le).mpr (w.width_bounds hk hη _).2)

end Window

/-! ## Covariance of the actual rear splice under a change of scale -/

theorem scale_cut (hk : 0 < k) (ha : 0 < a) (η : ℝ) :
    cut (k * a) (k * η) = k * cut a η := by
  unfold cut
  field_simp

theorem scale_cylinder (hk : 0 < k) (ha : 0 < a) (η : ℝ) :
    cylinder (k * a) (k * η) = k * cylinder a η := by
  unfold cylinder
  field_simp

theorem scale_rear (hk : 0 < k) (ha : 0 < a) (η q : ℝ) :
    rearRadius (k * a) (k * η) (k * q) = k * rearRadius a η q := by
  have hw : weight (k * a) (k * η) (k * q) = weight a η q := by
    rw [weight, weight, scale_cut hk ha, scale_cylinder hk ha,
      ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hk.ne']
  rw [rearRadius, rearRadius, hw, mul_pow, mul_pow k q, ← mul_sub,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  ring

theorem positive_cut (ha : 0 < a) (hη : 0 ≤ η) (ht : η ≤ a / 100) :
    0 < cut a η := lt_of_lt_of_le (by positivity) (cut_lower ha hη ht)

theorem positive_cylinder (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100) :
    0 < cylinder a η :=
  (positive_cut ha hη.le ht).trans (cut_lt_cylinder ha hη).1

theorem cylinder_inside (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100) :
    cylinder a η ^ 2 + η ^ 2 < a ^ 2 := by
  have hd : a * cylinder a η = a ^ 2 - η ^ 2 := by
    rw [cylinder,mul_sub,mul_div_cancel₀ _ ha.ne']
    ring
  nlinarith only [hd, mul_pos (positive_cylinder ha hη ht)
    (sub_pos.mpr (cut_lt_cylinder ha hη).2)]

/-- There is room even to put both transition stations past the spherical
envelope in distance, irrespective of how small the exterior gap is. -/
theorem choose_window (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100) (hR : a < R) :
    ∃ w : Window, Fits w a η R ∧ a ^ 2 < w.lo ^ 2 + η ^ 2 ∧
      w.hi < Real.sqrt (R ^ 2 - η ^ 2) := by
  have hd := cylinder_inside ha hη ht
  have hp : 0 < a ^ 2 - η ^ 2 := by linarith only [hd,sq_nonneg (cylinder a η)]
  have hR' := sub_lt_sub_left ((sq_lt_sq₀ ha.le (ha.trans hR).le).mpr hR) (η ^ 2)
  have hlt : Real.sqrt (a ^ 2 - η ^ 2) < Real.sqrt (R ^ 2 - η ^ 2) :=
    Real.sqrt_lt_sqrt hp.le (by linarith only [hR'])
  obtain ⟨l,hl,hl'⟩ := exists_between hlt
  obtain ⟨u,hu,hu'⟩ := exists_between hl'
  have h0 := (Real.sqrt_nonneg _).trans_lt hl
  have h1 := (sq_lt_sq₀ (Real.sqrt_nonneg _) h0.le).mpr hl
  rw [Real.sq_sqrt hp.le] at h1
  have h2 := (sq_lt_sq₀ (h0.trans hu).le (Real.sqrt_nonneg _)).mpr hu'
  rw [Real.sq_sqrt (by linarith only [hp,hR'])] at h2
  refine ⟨⟨l,u,h0,hu⟩,⟨ha,hη,ht,hR,?_,?_⟩,?_,hu'⟩
  · exact (sq_lt_sq₀ (positive_cylinder ha hη ht).le h0.le).mp (by linarith only [hd,h1])
  · change u ^ 2 + η ^ 2 < R ^ 2
    linarith only [h2]
  · change a ^ 2 < l ^ 2 + η ^ 2
    linarith only [h1]

/-- In the blend interval the cylindrical radius is below the spherical
radius. This gives the ball estimate right up to the start of the cylinder. -/
theorem splice_envelope (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100)
    (hq : q ∈ Icc (-a) (cylinder a η)) :
    q ^ 2 + rearRadius a η q ^ 2 ≤ a ^ 2 := by
  rcases le_or_gt q (cut a η) with h | h
  · have hq' := sq_le_sq' hq.1 (hq.2.trans (cut_lt_cylinder ha hη).2.le)
    rw [rear_spherical ha hη h, Real.sq_sqrt (sub_nonneg.mpr hq')]
    linarith
  have hq' := (sq_le_sq₀ ((positive_cut ha hη.le ht).trans h).le
    (positive_cylinder ha hη ht).le).mpr hq.2
  have hb : η ^ 2 ≤ a ^ 2 - q ^ 2 := by linarith only [hq',cylinder_inside ha hη ht]
  have h0 := (sq_nonneg η).trans hb
  have hs := (Real.le_sqrt hη.le h0).mpr hb
  have hw : weight a η q ∈ Icc (0 : ℝ) 1 := MarkedBend.Cutoff.admissible.range _
  have hR : rearRadius a η q ≤ Real.sqrt (a ^ 2 - q ^ 2) := by
    unfold rearRadius
    linarith only [mul_le_mul_of_nonneg_left hs hw.1]
  have hR' := (Real.le_sqrt (rear_positive ha hη ht h.le).le h0).mp hR
  linarith only [hR']

/-- The axial description uses the same rearRadius on the cap, including
its pole, on the blend, and thence on the original straight cylinder. -/
def Stem (v : E) (a η : ℝ) (X : E) : Prop :=
  -a ≤ ax v X ∧ ‖normal v X‖ = rearRadius a η (ax v X)

theorem Stem.nonzero (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100)
    (h : Stem v a η X) : X ≠ 0 := by
  rintro rfl
  have hn := h.2
  simp only [normal,ax,inner_zero_left,zero_smul,sub_zero,norm_zero] at hn
  rw [rear_spherical ha hη (positive_cut ha hη.le ht).le, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Real.sqrt_sq ha.le] at hn
  exact ha.ne hn

namespace Window

/-- A single formula in the new axial coordinate. For positive k the
first summand is exactly the rear radius for the two scaled sizes. -/
def radius (w : Window) (a η k r : ℝ) : ℝ :=
  k * rearRadius a η (r / k) + η * (w.gain k r - k)

def Result (w : Window) (v : E) (a η k : ℝ) (Y : E) : Prop :=
  -(k * a) ≤ ax v Y ∧ ‖normal v Y‖ = w.radius a η k (ax v Y)

theorem radius_smooth (w : Window) (ha : 0 < a) (hη : 0 < η)
    (hk : 0 < k) (hr : -(k * a) < r) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => w.radius a η x.1 x.2) (k,r) := by
  have hu : -a < r / k := (lt_div_iff₀ hk).mpr (by linarith only [hr])
  have hd : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.2 / x.1) (k,r) :=
    contDiffAt_snd.div contDiffAt_fst hk.ne'
  exact (contDiffAt_fst.mul ((rear_smooth ha hη hu).comp (k,r) hd)).add
    (contDiffAt_const.mul (w.gain_smooth.contDiffAt.sub contDiffAt_fst))

theorem radius_inner (ha : 0 < a) (hk : 0 < k) (hr : r ≤ w.lo) (η : ℝ) :
    w.radius a η k r = rearRadius (k * a) (k * η) r := by
  have he := scale_rear hk ha η (r / k)
  rw [mul_div_cancel₀ _ hk.ne'] at he
  rw [radius, gain_low hr, sub_self, mul_zero, add_zero, ← he]

theorem radius_outer (w : Window) (ha : 0 < a) (hη : 0 < η) (hk : 0 < k)
    (hr : k * cylinder a η ≤ r) :
    w.radius a η k r = w.width k η r := by
  have h : cylinder a η ≤ r / k := (le_div_iff₀ hk).mpr (by rwa [mul_comm])
  rw [radius,rear_cylindrical ha hη h,width]
  ring

theorem radius_pos (w : Window) (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100)
    (hk : k ∈ Ioc (0 : ℝ) 1) (hr : -(k * a) < r) :
    0 < w.radius a η k r := by
  have hu : -a < r / k := (lt_div_iff₀ hk.1).mpr (by linarith only [hr])
  have hp : 0 < rearRadius a η (r / k) := by
    rcases le_or_gt (cut a η) (r / k) with h | h
    · exact rear_positive ha hη ht h
    rw [rear_spherical ha hη h.le]
    have hx := h.trans ((cut_lt_cylinder ha hη).1.trans (cut_lt_cylinder ha hη).2)
    exact Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hu)])
  exact add_pos_of_pos_of_nonneg (mul_pos hk.1 hp)
    (mul_nonneg hη.le (sub_nonneg.mpr (w.gain_bounds hk r).1))

theorem transported (h : Fits w a η R) (hk : k ∈ Ioc (0 : ℝ) 1) (q : ℝ) :
    w.radius a η k (w.z k q) = w.gain k (w.z k q) * rearRadius a η q := by
  rcases le_or_gt q w.lo with hq | hq
  · rw [radius_inner h.size hk.1 (inner hk hq), gain_low (inner hk hq),
      z_low hq, scale_rear hk.1 h.size]
  have hc := (w.strict hk).monotone (h.low.trans hq).le
  rw [z_low h.low.le] at hc
  rw [radius_outer w h.size h.neck hk.1 hc, rear_cylindrical h.size h.neck (h.low.trans hq).le,
    width, mul_comm]

/-- Neither a gap nor a doubled parallel occurs at the scaled join. -/
theorem join (h : Fits w a η R) (hk : k ∈ Ioc (0 : ℝ) 1) :
    w.z k (cylinder a η) = cylinder (k*a) (k*η) ∧
    BijOn (w.z k) (Ici (cylinder a η)) (Ici (cylinder (k*a) (k*η))) ∧
    (∀ᶠ r in 𝓝 (cylinder (k*a) (k*η)),
      w.radius a η k r = rearRadius (k*a) (k*η) r) ∧
    ∀ r ∈ Icc (cylinder (k*a) (k*η)) w.lo, w.radius a η k r = k * η := by
  rw [scale_cylinder hk.1 h.size]
  refine ⟨z_low h.low.le k, coverage hk h.low.le, ?_, ?_⟩
  · have hlt := (mul_le_of_le_one_left (positive_cylinder h.size h.neck h.thin).le hk.2).trans_lt
      h.low
    filter_upwards [Iio_mem_nhds hlt] with r hr
    exact radius_inner h.size hk.1 (le_of_lt hr) η
  · intro r hr
    rw [radius_outer w h.size h.neck hk.1 hr.1, width_inner hr.2]

theorem result_iff (h : Fits w a η R) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) (X : E) :
    w.Result v a η k (w.carry v k X) ↔ Stem v a η X := by
  have hl : -a ≤ w.lo := (neg_nonpos.mpr h.size.le).trans w.positive.le
  have hl' : w.z k (-a) = -(k*a) := by rw [z_low hl, mul_neg]
  rw [Result, Stem, carry_ax w hv, carry_normal w hv, transported h hk,
    norm_smul,Real.norm_eq_abs, abs_of_pos (w.gain_pos hk _), ← hl',
    (w.strict hk).le_iff_le, mul_right_inj' (w.gain_pos hk _).ne']

theorem full_image (h : Fits w a η R) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    BijOn (w.carry v k) {X | Stem v a η X} {Y | w.Result v a η k Y} := by
  refine ⟨fun X hX => (result_iff h hv hk X).mpr hX, (w.left hv hk).injective.injOn, ?_⟩
  intro Y hY
  obtain ⟨X,rfl⟩ := (w.right hv hk).surjective Y
  exact ⟨X,(result_iff h hv hk X).mp hY,rfl⟩

end Window

/-! ## Exact support and gluing to an arbitrary unchanged exterior -/

namespace Window

theorem shrinking (w : Window) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) (X : E) :
    ‖w.carry v k X‖ ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [split_length hv (w.carry v k X), split_length hv X, carry_ax w hv, carry_normal w hv,
    norm_smul, Real.norm_eq_abs, abs_of_pos (w.gain_pos hk _)]
  apply add_le_add
  · rw [z,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (w.gain_pos hk _).le (w.gain_bounds hk _).2)
  · exact (sq_le_sq₀ (mul_nonneg (w.gain_pos hk _).le (norm_nonneg _)) (norm_nonneg _)).mpr
      (mul_le_of_le_one_left (norm_nonneg _) (w.gain_bounds hk _).2)

/-- With an arbitrary window the cap may exceed the distance bound for
the cylindrical part. The optional stronger choice in choose_window makes
this maximum equal to the second entry. -/
def bound (w : Window) (a η : ℝ) : ℝ := max (a ^ 2) (w.hi ^ 2 + η ^ 2)

theorem strict_bound (h : Fits w a η R) : w.bound a η < R ^ 2 :=
  max_lt ((sq_lt_sq₀ h.size.le (h.size.trans h.inside).le).mpr h.inside) h.high

theorem bound_sharp (hw : a ^ 2 ≤ w.lo ^ 2 + η ^ 2) :
    w.bound a η = w.hi ^ 2 + η ^ 2 :=
  max_eq_right (hw.trans (add_le_add_left
    ((sq_le_sq₀ w.positive.le (w.positive.trans w.ordered).le).mpr w.ordered.le) _))

theorem core_bound (h : Fits w a η R) (hv : ‖v‖ = 1) (hX : Stem v a η X)
    (hq : ax v X ≤ w.hi) : ‖X‖ ^ 2 ≤ w.bound a η := by
  rw [split_length hv X, hX.2]
  rcases le_or_gt (ax v X) (cylinder a η) with hc | hc
  · exact (splice_envelope h.size h.neck h.thin ⟨hX.1,hc⟩).trans (le_max_left _ _)
  rw [rear_cylindrical h.size h.neck hc.le]
  have h0 := (positive_cylinder h.size h.neck h.thin).trans hc
  exact (add_le_add ((sq_le_sq₀ h0.le (h0.le.trans hq)).mpr hq) le_rfl).trans
    (le_max_right _ _)

theorem no_return (h : Fits w a η R) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1)
    (hX : Stem v a η X) :
    w.carry v k X = X ∨
      ‖w.carry v k X‖ ^ 2 ≤ ‖X‖ ^ 2 ∧ ‖X‖ ^ 2 ≤ w.bound a η ∧ w.bound a η < R ^ 2 := by
  rcases le_total w.hi (ax v X) with hq | hq
  · exact Or.inl (carry_high hq k)
  exact Or.inr ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (w.shrinking hv hk X),
    core_bound h hv hX hq, strict_bound h⟩

theorem collar (h : Fits w a η R) (hv : ‖v‖ = 1) (hX : Stem v a η X)
    (hb : w.bound a η < ‖X‖ ^ 2) :
    ∀ᶠ Y in 𝓝 X, ∀ k, w.carry v k Y = Y := by
  have hu : w.hi < ax v X := lt_of_not_ge fun hq => hb.not_ge (core_bound h hv hX hq)
  filter_upwards [(ax_smooth v).continuous.continuousAt.eventually (lt_mem_nhds hu)]
    with Y hY k
  exact carry_high (le_of_lt hY) k

/-- On the actual finger the seam lies wholly in the fixed half-space.
Unrelated points of the boundary are not part of the local source. -/
def patch (w : Window) (v : E) (R k : ℝ) (X : E) : E :=
  if ‖X‖ < R then w.carry v k X else X

theorem patch_fixed (w : Window) (v : E) (k : ℝ) (hX : R ≤ ‖X‖) : w.patch v R k X = X :=
  if_neg hX.not_gt

theorem patch_one (w : Window) (v : E) (R : ℝ) (X : E) : w.patch v R 1 X = X := by
  simp [patch,carry_one]

theorem patch_near (h : Fits w a η R) (hv : ‖v‖ = 1) (hX : Stem v a η X) :
    ∀ᶠ Y in 𝓝 X, ∀ k, w.patch v R k Y = w.carry v k Y := by
  rcases lt_or_ge ‖X‖ R with hb | hb
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hb)] with Y hY k
    exact if_pos hY
  have hb' := (strict_bound h).trans_le
    ((sq_le_sq₀ (h.size.trans h.inside).le (norm_nonneg _)).mpr hb)
  filter_upwards [collar h hv hX hb'] with Y hY k
  simp [patch,hY]

theorem patch_eq (h : Fits w a η R) (hv : ‖v‖ = 1) (hX : Stem v a η X) (k : ℝ) :
    w.patch v R k X = w.carry v k X := (patch_near h hv hX).self_of_nhds k

theorem patch_inj (w : Window) (hv : ‖v‖ = 1) (R : ℝ) (hk : k ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (w.patch v R k) := by
  intro X Y he
  unfold patch at he
  split_ifs at he with hx hy hy
  · exact (w.left hv hk).injective he
  · exact False.elim (hy (he ▸ (w.shrinking hv hk X).trans_lt hx))
  · exact False.elim (hx (he.symm ▸ (w.shrinking hv hk Y).trans_lt hy))
  · exact he

theorem patch_smooth (h : Fits w a η R) (hv : ‖v‖ = 1)
    (hX : Stem v a η X ∨ R < ‖X‖) (k : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ × E => w.patch v R u.1 u.2) (k,X) := by
  rcases hX with hX | hX
  · apply (w.carry_smooth v).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (patch_near h hv hX)]
      with u hu
    exact hu u.1
  apply contDiffAt_snd.congr_of_eventuallyEq
  filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hX)]
    with u hu
  exact patch_fixed w v u.1 (le_of_lt hu)

theorem patch_rank (h : Fits w a η R) (hv : ‖v‖ = 1)
    (hX : Stem v a η X ∨ R < ‖X‖) (hk : k ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (w.patch v R k) X) := by
  rcases hX with hX | hX
  · have he : w.patch v R k =ᶠ[𝓝 X] w.carry v k := by
      filter_upwards [patch_near h hv hX] with Y hY
      exact hY k
    rw [he.fderiv_eq]
    exact w.rank hv hk X
  have he : w.patch v R k =ᶠ[𝓝 X] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hX)] with Y hY
    exact patch_fixed w v k (le_of_lt hY)
  rw [he.fderiv_eq,fderiv_id]
  exact Function.injective_id

theorem patch_avoids (h : Fits w a η R) (hv : ‖v‖ = 1)
    (hX : Stem v a η X ∨ R < ‖X‖) (hk : k ∈ Ioc (0 : ℝ) 1) :
    w.patch v R k X ≠ 0 := by
  rcases hX with hX | hX
  · rw [patch_eq h hv hX]
    exact w.carry_avoid hv hk (hX.nonzero h.size h.neck h.thin)
  rw [patch_fixed w v k hX.le]
  exact norm_pos_iff.mp ((h.size.trans h.inside).trans hX)

/-- Surjectivity here refers to the actual patch cut by the original
closed ball, not just a formal infinite extension of the radial stem. -/
theorem patch_image (h : Fits w a η R) (hv : ‖v‖ = 1) (hk : k ∈ Ioc (0 : ℝ) 1) :
    BijOn (w.patch v R k) {X | Stem v a η X ∧ ‖X‖ ≤ R}
      {Y | w.Result v a η k Y ∧ ‖Y‖ ≤ R} := by
  refine ⟨?_, (w.patch_inj hv R hk).injOn, ?_⟩
  · rintro X ⟨hX,hR⟩
    rw [patch_eq h hv hX]
    exact ⟨(result_iff h hv hk X).mpr hX, (w.shrinking hv hk X).trans hR⟩
  · rintro Y ⟨hY,hR⟩
    obtain ⟨X,hX,rfl⟩ := (full_image h hv hk).surjOn hY
    have he := patch_eq h hv hX k
    refine ⟨X,⟨hX,?_⟩,he⟩
    by_contra! hlt
    rw [← he, patch_fixed w v k hlt.le] at hR
    exact hlt.not_ge hR

end Window

/-! ## A smooth clock, choice of scale and the complete inner endpoint -/

def clock (κ t : ℝ) : ℝ := 1 - (1 - κ) * Real.smoothTransition t

theorem clock_smooth (κ : ℝ) : ContDiff ℝ ∞ (clock κ) :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

theorem clock_range (hκ : κ ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    clock κ t ∈ Ioc (0 : ℝ) 1 := by
  have h0 := sub_nonneg.mpr hκ.2
  have h1 := mul_le_of_le_one_right h0 (Real.smoothTransition.le_one t)
  exact ⟨by unfold clock; linarith only [h1,hκ.1],
    sub_le_self _ (mul_nonneg h0 (Real.smoothTransition.nonneg _))⟩

theorem clock_first (κ : ℝ) (ht : t ≤ 0) : clock κ t = 1 := by
  simp [clock, Real.smoothTransition.zero_of_nonpos ht]

theorem clock_last (κ : ℝ) (ht : 1 ≤ t) : clock κ t = κ := by
  simp [clock, Real.smoothTransition.one_of_one_le ht]

def reduction (a L : ℝ) : ℝ := (L / 10000) / a

theorem reduced (ha : 0 < a) (hη : 0 < η) (ht : η ≤ a / 100)
    (hL : 0 < L) (hδ : L / 10000 < a / 2) :
    reduction a L ∈ Ioc (0 : ℝ) 1 ∧
    reduction a L * a = L / 10000 ∧ reduction a L * η ∈ Ioc (0 : ℝ) (L / 1000000) := by
  have hk : 0 < reduction a L := by unfold reduction; positivity
  have he : reduction a L * a = L / 10000 := div_mul_cancel₀ _ ha.ne'
  refine ⟨⟨hk, (div_le_iff₀ ha).mpr (by linarith only [ha,hδ])⟩, he, mul_pos hk hη, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left ht hk.le,he]

theorem reduced_strict (ha : 0 < a) (ht : η < a / 100) (hL : 0 < L) :
    reduction a L * η < (L / 10000) / 100 := by
  have hk : 0 < reduction a L := by unfold reduction; positivity
  have he : reduction a L * a = L / 10000 := div_mul_cancel₀ _ ha.ne'
  linarith only [mul_lt_mul_of_pos_left ht hk,he]

theorem scale_room (h : Fits w a η R) (hL : L ≤ a / 20) :
    L / 10000 < a / 2 ∧ 10 * L < w.lo ∧ 10 * L < R := by
  have hlo := (cut_lower h.size h.neck.le h.thin).trans_lt
    ((cut_lt_cylinder h.size h.neck).1.trans h.low)
  constructor
  · linarith only [hL,h.size]
  constructor
  · linarith only [hL,h.size,hlo]
  · linarith only [hL,h.size,h.inside]

theorem choose_scale (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ L ≤ a / 20 ∧ 10 * L < b := by
  refine ⟨min (a / 20) (b / 20), by positivity, min_le_left _ _, ?_⟩
  linarith only [min_le_right (a / 20) (b / 20), hb]

namespace Window

def movie (w : Window) (v : E) (R κ t : ℝ) : E → E := w.patch v R (clock κ t)

theorem movie_smooth (h : Fits w a η R) (hv : ‖v‖ = 1)
    (hX : Stem v a η X ∨ R < ‖X‖) (κ t : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ × E => w.movie v R κ u.1 u.2) (t,X) :=
  (patch_smooth h hv hX (clock κ t)).comp (f := fun u : ℝ × E => (clock κ u.1,u.2)) (t,X)
    (((clock_smooth κ).contDiffAt.comp (t,X) contDiffAt_fst).prodMk contDiffAt_snd)

theorem movie_collar (h : Fits w a η R) (hv : ‖v‖ = 1) (hX : Stem v a η X)
    (hb : w.bound a η < ‖X‖ ^ 2) (κ : ℝ) :
    ∀ᶠ Y in 𝓝 X, ∀ t, w.movie v R κ t Y = Y := by
  filter_upwards [collar h hv hX hb] with Y hY t
  simp [movie,patch,hY]

theorem before_boundary (h : Fits w a η R) : w.lo < R := by
  apply w.ordered.trans
  exact (sq_lt_sq₀ (w.positive.trans w.ordered).le (h.size.trans h.inside).le).mp
    (by linarith only [h.high,sq_nonneg η])

/-- Separation of the taper from the entire inner region uses only the
new axial coordinate. There is no hypothesis relating η to L here. -/
theorem taper_clear (hv : ‖v‖ = 1) (hlo : 10 * L < w.lo) (hY : w.lo ≤ ax v Y) :
    10 * L < ‖Y‖ := by
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm Y v)
  rw [hv, mul_one] at hu
  exact hlo.trans_le (hY.trans hu)

theorem final_inner (h : Fits w a η R) (hv : ‖v‖ = 1)
    (hL : 0 < L) (hδ : L / 10000 < a / 2) (hlo : 10 * L < w.lo) (ht : 1 ≤ t)
    (hY : ‖Y‖ ≤ 10 * L) :
    Y ∈ w.movie v R (reduction a L) t '' {X | Stem v a η X ∧ ‖X‖ ≤ R} ↔
    Stem v (L / 10000) (reduction a L * η) Y := by
  have hR := hlo.trans (before_boundary h)
  obtain ⟨hk,he,_⟩ := reduced h.size h.neck h.thin hL hδ
  have hq : ax v Y ≤ w.lo := le_of_not_gt fun hq => hY.not_gt (taper_clear hv hlo hq.le)
  rw [movie,clock_last _ ht,(patch_image h hv hk).image_eq]
  change w.Result v a η (reduction a L) Y ∧ ‖Y‖ ≤ R ↔ _
  rw [and_iff_left (hY.trans hR.le), Result, radius_inner h.size hk.1 hq, he, Stem]

/-- A local source can extend in any manner into the strict exterior.
On the boundary only the prescribed straight cylinder is used. -/
theorem contraction (h : Fits w a η R) (hv : ‖v‖ = 1) (hL : 0 < L)
    (hδ : L / 10000 < a / 2) (hlo : 10 * L < w.lo) :
    let κ := reduction a L
    let F := w.movie v R κ
    κ * η ∈ Ioc (0 : ℝ) (L / 1000000) ∧
    (∀ t ≤ 0, F t = id) ∧
    (∀ t ≥ 1, F t = w.patch v R κ ∧
      ∀ Y, ‖Y‖ ≤ 10 * L →
        (Y ∈ F t '' {X | Stem v a η X ∧ ‖X‖ ≤ R} ↔ Stem v (L / 10000) (κ * η) Y)) ∧
    (∀ t X, R ≤ ‖X‖ → F t X = X) ∧
    ∀ t, Function.Injective (F t) ∧
      ∀ X, Stem v a η X ∨ R < ‖X‖ →
        ContDiffAt ℝ ∞ (fun u : ℝ × E => F u.1 u.2) (t,X) ∧
        Function.Injective (fderiv ℝ (F t) X) ∧ F t X ≠ 0 := by
  obtain ⟨hκ,_,hε⟩ := reduced h.size h.neck h.thin hL hδ
  refine ⟨hε, ?_, ?_, fun _ _ hX => patch_fixed w v _ hX, ?_⟩
  · intro t ht
    funext X
    rw [movie,clock_first _ ht,patch_one,id_eq]
  · intro t ht
    exact ⟨by rw [movie,clock_last _ ht], fun _ hY => final_inner h hv hL hδ hlo ht hY⟩
  · intro t
    have hk := clock_range hκ t
    exact ⟨w.patch_inj hv R hk, fun _ hX =>
      ⟨movie_smooth h hv hX _ _,patch_rank h hv hX hk,patch_avoids h hv hX hk⟩⟩

/-- Composition with the original smooth immersion keeps its rank,
including at the pole, splice, and the cut by the boundary sphere. -/
theorem source_chart {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : Fits w a η R) (hv : ‖v‖ = 1) (hκ : κ ∈ Ioc (0 : ℝ) 1)
    {f : P → E} {p : P} (hf : ContDiffAt ℝ ∞ f p)
    (hrank : Function.Injective (fderiv ℝ f p)) (hX : Stem v a η (f p) ∨ R < ‖f p‖)
    (t : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ × P => w.movie v R κ u.1 (f u.2)) (t,p) ∧
    Function.Injective (fderiv ℝ ((w.movie v R κ t) ∘ f) p) := by
  have hm := movie_smooth h hv hX κ t
  refine ⟨hm.comp (f := fun u : ℝ × P => (u.1, f u.2)) (t,p)
    (contDiffAt_fst.prodMk (hf.comp (t,p) contDiffAt_snd)), ?_⟩
  have hs : ContDiffAt ℝ ∞ (w.movie v R κ t) (f p) :=
    hm.comp (f := fun Y : E => (t,Y)) (f p) (contDiffAt_const.prodMk contDiffAt_id)
  rw [fderiv_comp p (hs.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact (patch_rank h hv hX (clock_range hκ t)).comp hrank

end Window

/-! ## Two overstrong variants -/

/-- Making the final tip small relative to the initial one does not by
itself ensure the taper is outside the bend.  Here 10L lies strictly
inside the ball but at station 6L the original width still persists. -/
theorem small_tip_alone_false :
    ∃ (w : Window) (a η R L : ℝ), Fits w a η R ∧ η < a / 100 ∧ 0 < L ∧
      10 * L < R ∧ L / 10000 < a / 2 ∧
      L / 1000000 < w.radius a η (reduction a L) (6 * L) := by
  let w : Window := ⟨2,3,by norm_num,by norm_num⟩
  refine ⟨w,1,1/200,100,1,?_,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  · constructor <;> norm_num [w,cylinder]
  · rw [Window.radius_outer w (by norm_num) (by norm_num) (by norm_num [reduction])
      (by norm_num [reduction,cylinder]), Window.width_outer (by norm_num [w])]
    norm_num

/-- For an arbitrary legal pair of stations the cap can violate the
cylinder-only bound.  This remains true at a strictly reduced scale. -/
theorem cylinder_bound_on_cap_false :
    ∃ (w : Window) (a η R k : ℝ) (v X : E), Fits w a η R ∧ η < a / 100 ∧ ‖v‖ = 1 ∧
      Stem v a η X ∧ k ∈ Ioo (0 : ℝ) 1 ∧
      w.hi ^ 2 + η ^ 2 < ‖w.patch v R k X‖ ^ 2 := by
  let w : Window := ⟨999976/1000000,999980/1000000,by norm_num,by norm_num⟩
  let v : E := WithLp.toLp 2 ![(1 : ℝ),0,0]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← point_normSq]
    change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 ^ 2
    norm_num
  have hf : Fits w 1 (1/200) 2 := by constructor <;> norm_num [w,cylinder]
  have hx : ax v (-v) = -1 := by simp [ax, hv]
  have hs : Stem v 1 (1/200) (-v) := by
    rw [Stem, hx, rear_spherical hf.size hf.neck (by norm_num [cut]),normal,hx]
    norm_num
  refine ⟨w,1,1/200,2,999999/1000000,v,-v,hf,by norm_num,hv,hs,by norm_num,?_⟩
  rw [Window.patch_eq hf hv hs,Window.carry_low (by norm_num) (by rw [hx]; norm_num [w]),
    norm_smul, norm_neg, hv, Real.norm_eq_abs]
  norm_num [w]

end MarkedTaper
end

#print axioms MarkedTaper.choose_window
#print axioms MarkedTaper.Window.speed
#print axioms MarkedTaper.Window.coverage
#print axioms MarkedTaper.Window.homeomorph
#print axioms MarkedTaper.Window.rank
#print axioms MarkedTaper.Window.circle_injective
#print axioms MarkedTaper.Window.outward
#print axioms MarkedTaper.Window.cylinder_bound
#print axioms MarkedTaper.scale_rear
#print axioms MarkedTaper.Window.radius_smooth
#print axioms MarkedTaper.Window.radius_pos
#print axioms MarkedTaper.Window.join
#print axioms MarkedTaper.Window.full_image
#print axioms MarkedTaper.Window.no_return
#print axioms MarkedTaper.Window.movie_collar
#print axioms MarkedTaper.Window.patch_image
#print axioms MarkedTaper.Window.taper_clear
#print axioms MarkedTaper.Window.contraction
#print axioms MarkedTaper.Window.source_chart
#print axioms MarkedTaper.small_tip_alone_false
#print axioms MarkedTaper.cylinder_bound_on_cap_false
