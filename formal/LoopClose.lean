import LoopOrthogonal
import LoopLift

/-!
# Closing the lift by a moving rotation

At either end of a lifted loop, the unit quaternion is a constant sign
because the sphere is connected. Multiply on the left by the value at
one fixed point of the sphere. This makes both ends exactly the unit
quaternion. Its effect on tangent maps is a moving rotation of ambient
space, which can be undone without changing the number of events.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


def multiply (q r : W) := productQ (q 0) (r 0) (imag q) (imag r)

theorem multiply_spin (q r : W) :
    spin (multiply q r) = (spin q).comp (spin r) := by
  rw [multiply,qt_spin_prod,qt_eta,qt_eta]

theorem multiply_norm {q r : W} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    ‖multiply q r‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [multiply,qt_product_norm,qt_eta,qt_eta,hq,hr,one_pow,mul_one]

def imaginaryL : W →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := imag
    map_add' := by intro u v;ext i;fin_cases i <;>rfl
    map_smul' := by intro a u;ext i;fin_cases i <;>rfl }

theorem multiply_smooth : ContDiff ℝ ∞ (uncurry multiply) := by
  have hr : ContDiff ℝ ∞ (fun z : W × W => z.1 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).contDiff.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun z : W × W => z.2 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).contDiff.comp contDiff_snd
  have hu : ContDiff ℝ ∞ (fun z : W × W => imag z.1) := imaginaryL.contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun z : W × W => imag z.2) := imaginaryL.contDiff.comp contDiff_snd
  have hw := (crossL.contDiff.comp hu).clm_apply hv
  exact qt_linear.contDiff.comp (((hr.mul hs).sub (hu.inner ℝ hv)).prodMk
    (((hr.smul hv).add (hs.smul hu)).add hw))

theorem multiply_endpoint {q : W} (h : q = identitySpin ∨ q = -identitySpin) :
    multiply q q = identitySpin := by
  have hw : Orthogonalize.wedge 0 0 = 0 := (crossL 0).map_zero
  rcases h with h|h
  · rw [h,← qt_identity,multiply,qt_imag,qt_zero,productQ,hw]
    simp
  · have he : -identitySpin = quat (-1) 0 := by
      ext i;fin_cases i <;> simp [identitySpin]
    rw [h,he,multiply,qt_imag,qt_zero,productQ,hw]
    simp [qt_identity]

theorem spin_constant {r : S → W} (hs : Continuous r) (hu : ∀ x, ‖r x‖ = 1)
    (h : ∀ x, spin (r x) = ContinuousLinearMap.id ℝ V) (x y : S) : r x = r y := by
  have hr : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr _ _)
  let R := fun x y => r x = r y
  have he : ∀ x ∈ (univ : Set S), ∀ᶠ y in 𝓝[univ] x, R x y := by
    intro z _
    have hn : r z ≠ -r z := by
      intro ht
      have hz : (2:ℝ) • r z = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero];exact ht
      apply norm_ne_zero_iff.mp ((hu z).trans_ne one_ne_zero)
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [nhdsWithin_univ]
    filter_upwards [(hs.continuousAt (x:=z)).eventually_ne hn] with w hw
    exact (((spin_unit_fibre (hu w) (hu z)).mp ((h w).trans (h z).symm)).resolve_right hw).symm
  exact isPreconnected_univ.induction₂ R he (fun _ _ _ _ _ _ h k => Eq.trans h k)
    (fun _ _ _ _ h => Eq.symm h) (mem_univ x) (mem_univ y)

variable {q : QuaternionPath}

def close (q : QuaternionPath) : QuaternionPath :=
  fun t x => multiply (q t GP.anchor) (q t x)

theorem close_at (hs : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q)) (hu : ∀ t x, ‖q t x‖ = 1)
    {t : ℝ} (h : ∀ x, spin (q t x) = ContinuousLinearMap.id ℝ V) (x : S) :
    close q t x = identitySpin := by
  have hc : Continuous (q t) := hs.continuous.comp (continuous_const.prodMk continuous_id)
  have he := spin_constant hc (hu t) h GP.anchor x
  rw [close,he]
  exact multiply_endpoint ((spin_unit_fibre (hu t x) (by simp [identitySpin])).mp
    ((h x).trans spin_identity.symm))

theorem close_loop (hs : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q)) (hu : ∀ t x, ‖q t x‖ = 1)
    (h0 : ∀ x, spin (q 0 x) = ContinuousLinearMap.id ℝ V)
    (h1 : ∀ x, spin (q 1 x) = ContinuousLinearMap.id ℝ V) :
    QuaternionLoop (close q) := by
  have hv : ContMDiff Scene 𝓘(ℝ,W) ∞ (fun z : ℝ × S => q z.1 GP.anchor) :=
    hs.comp (contMDiff_fst.prodMk contMDiff_const)
  refine ⟨multiply_smooth.contMDiff.comp (hv.prodMk_space hs),fun t x => ?_,
    close_at hs hu h0,close_at hs hu h1⟩
  exact norm_ne_zero_iff.mp ((multiply_norm (hu t GP.anchor) (hu t x)).trans_ne one_ne_zero)

theorem undo_post {M : ℝ → Mat} {A : Family} (h : EvenRealization (post M A))
    (hM : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    (h0 : M 0 = ContinuousLinearMap.id ℝ V) (h1 : M 1 = ContinuousLinearMap.id ℝ V) :
    EvenRealization A := by
  let N := fun t => (M t).inverse
  have inv (t : ℝ) := Rooms.mat_iso _ (hi t)
  have hs : ContDiff ℝ ∞ N := contDiff_iff_contDiffAt.mpr
    (fun t => (inv t).contDiffAt_map_inverse.comp t hM.contDiffAt)
  have hn (t) : Injective (N t) := (inv t).inverse.injective
  have hl (t : ℝ) (w : V) : N t (M t w) = w := (inv t).inverse_apply_eq.mpr rfl
  have he (t : ℝ) (ht : M t = ContinuousLinearMap.id ℝ V) :
      N t = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext;intro w
    simpa only [ht,ContinuousLinearMap.id_apply] using hl t w
  obtain ⟨F,n,hf,hn',hr⟩ := h
  obtain ⟨G,hg,hr'⟩ := hf.act_based hr hs hn (he _ h0) (he _ h1)
  have hu : post N (post M A) = A := by
    funext t x;apply ContinuousLinearMap.ext;intro v;exact hl t _
  rw [hu] at hr'
  exact ⟨G,n,hg,hn',hr'⟩

theorem lifted_even (hp : PulseInduction) (hs : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q))
    (hu : ∀ t x, ‖q t x‖ = 1)
    (h0 : ∀ x, spin (q 0 x) = ContinuousLinearMap.id ℝ V)
    (h1 : ∀ x, spin (q 1 x) = ContinuousLinearMap.id ℝ V) :
    EvenRealization (ofQuat q) := by
  let M := fun t => spin (q t GP.anchor)
  have hM : ContDiff ℝ ∞ M := spin_smooth.comp
    ((hs.comp (contMDiff_id.prodMk contMDiff_const)).contDiff)
  have hi (t) : Injective (M t) :=
    spin_injective _ (norm_ne_zero_iff.mp ((hu t GP.anchor).trans_ne one_ne_zero))
  have he : ofQuat (close q) = post M (ofQuat q) := by
    funext t x
    change (spin (close q t x)).comp (mvfderiv (𝓡 2) unit x) = _
    rw [close,multiply_spin]
    rfl
  have ht := pulse_even hp (close_loop hs hu h0 h1)
  rw [he] at ht
  exact undo_post ht hM hi (h0 _) (h1 _)

end SphereQ.Loops
end
#print axioms SphereQ.Loops.lifted_even
