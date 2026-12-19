import LoopGlue
import LoopQuaternion

/-!
# Acting on a square of tangent maps by a moving invertible matrix
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops

variable {A B C : Family} {H : Params → Fibre} {F G : Movie}

variable {M : ℝ → Mat} {f g f' g' : Map} {m : ℕ}

def post (M : ℝ → Mat) (A : Family) : Family := fun t x => (M t).comp (A t x)

def conjugate (M : ℝ → Mat) : Change :=
  fun t => coordinates.comp ((M t).comp vector)

def acted (M : ℝ → Mat) (F : Movie) : Movie := fun t => conjugate M t ∘ F t

theorem conjugate_smooth (h : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (conjugate M) :=
  contDiff_const.clm_comp (h.clm_comp contDiff_const)

theorem conjugate_inj (h : ∀ t, Injective (M t)) (t : ℝ) : Injective (conjugate M t) :=
  coords_inj.comp ((h t).comp vec_inj)

theorem post_reg (h : smooth₂ H) (hM : ContDiff ℝ ∞ M) :
    smooth₂ (fun p x => (M p.2).comp (H p x)) := by
  intro z
  have hm : ContMDiff Box 𝓘(ℝ,Mat) ∞ (fun w : Params × S => M w.1.2) :=
    hM.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)
  have ht := contMDiffAt_one_jet_eucl_bundle'.mp (h z)
  apply contMDiffAt_one_jet_eucl_bundle'.mpr
  refine ⟨contMDiffAt_snd,?_⟩
  simp only [packet]
  exact (hm z).clm_comp ht.2

theorem Rel.post (h : Rel A B) (hM : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t)) :
    Rel (Loops.post M A) (Loops.post M B) := by
  obtain ⟨H,h⟩ := h
  refine ⟨_,post_reg h.reg hM,fun _ x => (hi _).comp (h.inj _ x),?_,?_,?_,?_⟩
  · intro t;rw [h.left];rfl
  · intro t;rw [h.right];rfl
  · intro s;rw [h.start];rfl
  · intro s;rw [h.finish];rfl

theorem slopes_acted (hr : Regular F) (M : ℝ → Mat) :
    slopes (acted M F) = post M (slopes F) := by
  funext t x
  have he : ⇑vector ∘ acted M F t = M t ∘ (⇑vector ∘ F t) := by
    funext u
    simp [acted,conjugate]
  change mvfderiv (𝓡 2) (⇑vector ∘ acted M F t) x = _
  rw [he]
  change mfderiv (𝓡 2) 𝓘(ℝ,V) (M t ∘ (⇑vector ∘ F t)) x = _
  rw [mfderiv_comp x ((M t).contMDiff (n:=∞) _ |>.mdifferentiableAt (by simp))
      (((coords_to_immersion (F t) (hr.2 t)).contMDiff x).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,(M t).fderiv]
  rfl

theorem Leg.acted (hf : Leg F f g m) (hM : ContDiff ℝ ∞ M)
    (hi : ∀ t, Injective (M t))
    (h0 : ∀ t ≤ 0, conjugate M t ∘ f = f') (h1 : ∀ t ≥ 1, conjugate M t ∘ g = g') :
    Leg (Loops.acted M F) f' g' m :=
  hf.rotate (conjugate_smooth hM) (conjugate_inj hi) h0 h1

def minus : ℝ → Mat := fun _ => -ContinuousLinearMap.id ℝ V

theorem minus_inj (t : ℝ) : Injective (minus t) := neg_injective

theorem minus_action (t : ℝ) (y : Y) : conjugate minus t y = -y := by
  change coordinates (-vector y) = _
  rw [map_neg,coord_vec]

theorem negative (hf : Leg F outward inward m) :
    Leg (acted minus F) inward outward m :=
  hf.acted contDiff_const minus_inj (fun t _ => funext fun x => minus_action t (outward x))
    (fun t _ => funext fun x => (minus_action t (inward x)).trans (neg_neg _))

theorem post_clock (h : Field A) (hM : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t)) :
    Rel (post M A) (post (M ∘ smoothStep) A) := by
  have hr := h.refl.post hM hi
  have h1 := hr.source.retime smoothStep.smooth smoothStep.zero smoothStep.one
  have h2 := (h.retime smoothStep.smooth smoothStep.zero smoothStep.one).symm.post
    (hM.comp smoothStep.smooth) (fun _ => hi _)
  exact h1.trans h2

theorem Leg.act_based (hf : Leg F f g m) (hr : Rel A (slopes F))
    (hM : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    (h0 : M 0 = ContinuousLinearMap.id ℝ V) (h1 : M 1 = ContinuousLinearMap.id ℝ V) :
    ∃ G, Leg G f g m ∧ Rel (post M A) (slopes G) := by
  let J := M ∘ smoothStep
  have hj : ContDiff ℝ ∞ J := hM.comp smoothStep.smooth
  have hn (t : ℝ) : Injective (J t) := hi _
  refine ⟨Loops.acted J F,hf.acted hj hn ?_ ?_,?_⟩
  · intro t ht;funext x
    simp [conjugate,J,smoothStep.of_lt (by linarith : t < 1/4),h0]
  · intro t ht;funext x
    simp [conjugate,J,smoothStep.of_gt (by linarith : 3/4 < t),h1]
  · rw [slopes_acted hf.reg]
    exact (post_clock hr.source hM hi).trans (hr.post hj hn)

end SphereQ.Loops
end
