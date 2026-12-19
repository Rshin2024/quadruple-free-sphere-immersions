import TestFour
import EventNormal

/-!
# The differential hypotheses of the simultaneous normal form

We use the actual full-sphere defining functions, centered at a crossing
of the movie. The four labels may be reordered arbitrarily, and any
choice of the four coorientations is allowed.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing
open scoped ContDiff

variable {U V W D X : Pt} {r c τ : ℝ} {γ : ℝ → Param} {I : Four} {o : Fin 4 → ℝ}

theorem det_kernel (h : det U V W ≠ 0) (hu : dot U D = 0) (hv : dot V D = 0)
    (hw : dot W D = 0) : D = 0 := by
  have hd (x : ℝ) (hx : det U V W * x = 0) : x = 0 := (mul_eq_zero.mp hx).resolve_left h
  unfold dot at hu hv hw
  apply Prod.ext
  · apply hd
    unfold det
    linear_combination (V.2.1 * W.2.2 - V.2.2 * W.2.1) * hu -
      (U.2.1 * W.2.2 - U.2.2 * W.2.1) * hv +
      (U.2.1 * V.2.2 - U.2.2 * V.2.1) * hw
  apply Prod.ext
  · apply hd
    unfold det
    linear_combination -(V.1 * W.2.2 - V.2.2 * W.1) * hu +
      (U.1 * W.2.2 - U.2.2 * W.1) * hv -
      (U.1 * V.2.2 - U.2.2 * V.1) * hw
  · apply hd
    unfold det
    linear_combination (V.1 * W.2.1 - V.2.1 * W.1) * hu -
      (U.1 * W.2.1 - U.2.1 * W.1) * hv +
      (U.1 * V.2.1 - U.2.1 * V.1) * hw

def levels (γ : ℝ → Param) (τ : ℝ) (X : Pt) (I : Four) (o : Fin 4 → ℝ) :
    World → Levels :=
  fun w k => o k * residual (γ (τ + w.1)) (X + w.2) (I k)

def affineAt (γ : ℝ → Param) (τ c : ℝ) :=
  ∀ᶠ t in 𝓝 τ, γ t = ((γ τ).1 + c * (t-τ),(γ τ).2)

theorem levels_smooth (hc : ContDiff ℝ ∞ γ) (τ : ℝ) (X : Pt) (I : Four) (o : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (levels γ τ X I o) := by
  apply contDiff_pi.mpr
  intro k
  unfold levels residual sq
  fun_prop

theorem levels_derivative (hc : ContDiff ℝ ∞ γ) (hg : affineAt γ τ c)
    (X : Pt) (I : Four) (o : Fin 4 → ℝ) (w : World) (k : Fin 4) :
    fderiv ℝ (levels γ τ X I o) 0 w k =
      o k * (2 * dot (X - center (I k)) w.2 - w.1 * c) := by
  have h := ((levels_smooth hc τ X I o).differentiable (by simp) 0).hasFDerivAt
  have hd := (hasDerivAt_id' (0 : ℝ)).smul_const w
  rw [one_smul] at hd
  have hd' := h.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply (hasDerivAt_pi.mp hd' k).unique
  apply ((residual_derivative (γ τ) X w.2 (w.1 * c) (I k)).const_mul (o k)).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => τ + t*w.1) (𝓝 0) (𝓝 τ) := by
    have hm : Continuous (fun t : ℝ => τ + t*w.1) := by fun_prop
    simpa [ContinuousAt] using hm.continuousAt (x := 0)
  filter_upwards [ht.eventually hg] with t he
  simp only [Function.comp_apply,levels,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [he,show (γ τ).1 + c * (τ + t*w.1 - τ) = (γ τ).1 + t * (w.1*c) by ring]

theorem levels_transverse (hc : ContDiff ℝ ∞ γ) (hg : affineAt γ τ c) (hn : c ≠ 0)
    (hI : Function.Injective I) (ho : ∀ k, o k ≠ 0)
    (hx : quadruple I (γ τ) X) (hd : ∀ k, normalDet (retained I k) X ≠ 0) :
    Transverse (levels γ τ X I o) := by
  have hker (w : World) (k : Fin 4) (he : fderiv ℝ (levels γ τ X I o) 0 w k = 0) :
      2 * dot (X - center (I k)) w.2 - w.1 * c = 0 := by
    rw [levels_derivative hc hg] at he
    exact (mul_eq_zero.mp he).resolve_left (ho k)
  refine ⟨?_,Eventually.of_forall fun _ => (levels_smooth hc τ X I o).contDiffAt,?_,?_⟩
  · funext k
    simp [levels,hx k]
  · intro a b he
    have hz : fderiv ℝ (levels γ τ X I o) 0 (a-b) = 0 := by rw [map_sub,he,sub_self]
    have hk (k : Fin 4) := hker (a-b) k (congrFun hz k)
    obtain ⟨hw,ht⟩ := trace_kernel hI hk
    exact sub_eq_zero.mp (Prod.ext ((mul_eq_zero.mp ht).resolve_right hn) hw)
  · intro k v hv
    have hk (l : Fin 3) : dot (X - center (retained I k l)) v = 0 := by
      have he := hker (0,v) _ (hv _ (Fin.succAbove_ne k l))
      simpa [retained] using he
    exact det_kernel (hd k) (hk 0) (hk 1) (hk 2)

theorem ready_transverse (hc : ContDiff ℝ ∞ γ) (hg : affineAt γ τ c) (hn : c ≠ 0)
    (hp : Ready (γ τ)) {a : Fin 4 → Fin 5} (ha : Function.Injective a)
    (ho : ∀ k, o k ≠ 0) (hx : quadruple (z ∘ a) (γ τ) X) :
    Transverse (levels γ τ X (z ∘ a) o) := by
  refine levels_transverse hc hg hn (z_strict.injective.comp ha) ho hx (fun k => ?_)
  exact hp.transverse (ha.comp (Fin.succAbove_right_injective (p := k))) (fun _ => hx _)

theorem four_affine (hr : 0 < r) : affineAt (fourPath r) 0 1 := by
  filter_upwards [four_germ hr] with t ht
  rw [ht,four_middle hr (t := 0) (by linarith) (by linarith)]
  simp

theorem loop_affine (h : Scale r) (s : Bool) (i : Fin 5) :
    affineAt (loop r) (eventTime r s i) (velocity s) := by
  unfold affineAt
  rw [loop_crossing h.pos h.small]
  exact loop_germ h.pos h.small s i

theorem Scale.four_transverse (h : Scale r) (e : Equiv.Perm (Fin 4)) (ho : ∀ k, o k ≠ 0) :
    Transverse (levels (fourPath r) 0 0 (labels 4 ∘ e) o) := by
  refine ready_transverse (four_smooth r) (four_affine h.pos) one_ne_zero (h.four_ready _)
    (a := (4 : Fin 5).succAbove ∘ e) (Fin.succAbove_right_injective.comp e.injective) ho ?_
  intro k
  rw [four_middle h.pos (by linarith [h.pos]) (by linarith [h.pos])]
  simp [residual,sq]

theorem Scale.five_transverse (h : Scale r) (s : Bool) (i : Fin 5)
    (e : Equiv.Perm (Fin 4)) (ho : ∀ k, o k ≠ 0) :
    Transverse (levels (loop r) (eventTime r s i) (crossingPt r s i) (labels i ∘ e) o) := by
  refine ready_transverse (loop_smooth r) (loop_affine h s i) (velocity_ne s) (h.loop_ready _)
    (a := i.succAbove ∘ e) (Fin.succAbove_right_injective.comp e.injective) ho ?_
  rw [loop_crossing h.pos h.small]
  exact fun k => (crossing_quadruple r s i _).mpr rfl (e k)

end TestSpheres
