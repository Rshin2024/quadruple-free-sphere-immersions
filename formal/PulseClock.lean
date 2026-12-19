import PulseAtom

/-!
# Placing the atom at a prescribed time

The rational clock maps the entire line into [0,1], fixes 0 and 1,
and has nonzero speed at its unique preimage of 1/2 in that interval.
Either temporal orientation is available.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Topology Function
open scoped ContDiff Manifold

variable {a t : ℝ} {q : QuaternionPath} {φ : ℝ → ℝ} {U : QuaternionPath → Prop}

def speed (d : ℝ) : Chart →L[ℝ] Chart :=
  (d • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ P)

theorem speed_apply (d : ℝ) (v : Chart) : speed d v = (d*v.1,v.2) := rfl

theorem speed_det (d : ℝ) : (speed d).det = d := by
  change LinearMap.det (LinearMap.prodMap (d • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (LinearMap.id : P →ₗ[ℝ] P)) = _
  rw [LinearMap.det_prodMap,LinearMap.det_smul,Module.finrank_self,
    LinearMap.det_id,LinearMap.det_id,pow_one,mul_one,mul_one]

theorem speed_injective {d : ℝ} (hd : d ≠ 0) : Injective (speed d) := by
  intro v w he
  rw [speed_apply,speed_apply] at he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact Prod.ext (mul_left_cancel₀ hd h1) h2

theorem reparam_derivative (hq : QuaternionLoop q) (c : S) (p : P)
    {d : ℝ} (hd : HasDerivAt φ d t) :
    fderiv ℝ (view (q ∘ φ) c) (t,p) =
      (fderiv ℝ (view q c) (φ t,p)).comp (speed d) := by
  let F := fun z : Chart => (φ z.1,z.2)
  have hd' : HasFDerivAt F (speed d) (t,p) := by
    have he : HasFDerivAt φ (d • ContinuousLinearMap.id ℝ ℝ) t := by
      have h : d • ContinuousLinearMap.id ℝ ℝ = ContinuousLinearMap.toSpanSingleton ℝ d := by
        apply ContinuousLinearMap.ext
        intro x
        change d*x = x*d
        ring
      rw [h]
      exact hd.hasFDerivAt
    exact (he.comp (t,p) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,p)))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,p)))
  exact (((view_smooth hq c).differentiable (by simp) (F (t,p))).hasFDerivAt.comp
    (t,p) hd').fderiv

def numerator (a t : ℝ) := ((1-a)*t)^2
def denominator (a t : ℝ) := numerator a t + (a*(1-t))^2
def clock (a t : ℝ) := numerator a t / denominator a t

theorem denominator_pos (ha : a ∈ Ioo (0:ℝ) 1) (t : ℝ) : 0 < denominator a t := by
  by_cases ht : t = 0
  · subst t; simpa [denominator,numerator] using sq_pos_of_pos ha.1
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (mul_ne_zero (sub_pos.mpr ha.2).ne' ht)) (sq_nonneg _)

theorem clock_smooth (ha : a ∈ Ioo (0:ℝ) 1) : ContDiff ℝ ∞ (clock a) := by
  have hn : ContDiff ℝ ∞ (numerator a) := by unfold numerator; fun_prop
  have hd : ContDiff ℝ ∞ (denominator a) := hn.add
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).pow 2)
  exact hn.div hd (fun t => (denominator_pos ha t).ne')

theorem clock_zero (a : ℝ) : clock a 0 = 0 := by simp [clock,numerator]

theorem clock_one (ha : a ∈ Ioo (0:ℝ) 1) : clock a 1 = 1 := by
  have h := (sub_pos.mpr ha.2).ne'
  simp [clock,denominator,numerator,h]

theorem clock_mem (ha : a ∈ Ioo (0:ℝ) 1) (t : ℝ) : clock a t ∈ interval := by
  unfold clock
  exact ⟨div_nonneg (sq_nonneg _) (denominator_pos ha t).le,
    (div_le_one (denominator_pos ha t)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem clock_mid (ha : a ∈ Ioo (0:ℝ) 1) (ht : t ∈ interval) : clock a t = 1/2 ↔ t = a := by
  rw [clock,div_eq_iff (denominator_pos ha t).ne',denominator,numerator]
  have h₁ := mul_nonneg (sub_nonneg.mpr ha.2.le) ht.1
  have h₂ := mul_nonneg ha.1.le (sub_nonneg.mpr ht.2)
  constructor
  · intro he
    have heq : (1-a)*t = a*(1-t) := (sq_eq_sq₀ h₁ h₂).mp (by linarith)
    linarith
  · rintro rfl
    ring

theorem clock_derivative (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (clock a) (1/(2*a*(1-a))) a := by
  have hn : HasDerivAt (numerator a) (2*((1-a)*a)*(1-a)) a := by
    have hd := (((hasDerivAt_id' a).const_mul (1-a)).pow 2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
    exact hd
  have hb : HasDerivAt (fun t => (a*(1-t))^2) (2*(a*(1-a))*(-a)) a := by
    have hd := ((((hasDerivAt_id' a).const_sub 1).const_mul a).pow 2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_neg,mul_one] at hd
    rw [mul_neg]
    exact hd
  have hd := hn.div (hn.add hb) (denominator_pos ha a).ne'
  apply hd.congr_deriv
  simp only [Pi.add_apply,numerator]
  have ha' := ha.1.ne'
  have hb' := (sub_pos.mpr ha.2).ne'
  rw [mul_comm a (1-a)]
  field_simp
  ring

def placed (a : ℝ) (u : S) (b : Bool) :=
  if b then atom u ∘ clock a else backward (atom u) ∘ clock a

theorem placed_loop (ha : a ∈ Ioo (0:ℝ) 1) (u : S) (b : Bool) :
    QuaternionLoop (placed a u b) := by
  cases b
  · exact retimed (reversed (atom_loop u)) (clock_smooth ha) (clock_zero a) (clock_one ha)
  exact retimed (atom_loop u) (clock_smooth ha) (clock_zero a) (clock_one ha)

theorem placed_basic (rules : PulseRules U) (ha : a ∈ Ioo (0:ℝ) 1) (u : S) (b : Bool) :
    U (placed a u b) := by
  cases b
  · exact (transfer_time rules (reversed (atom_loop u)) (clock_smooth ha) (clock_zero a)
      (clock_one ha)).mp (rules.reverse (atom_loop u) (rules.basic u))
  exact (transfer_time rules (atom_loop u) (clock_smooth ha) (clock_zero a)
    (clock_one ha)).mp (rules.basic u)

end SphereQ.Loops.Pulse
