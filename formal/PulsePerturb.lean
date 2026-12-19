import PulseSard

/-!
# A small based perturbation with transverse, time-separated hits

Only imaginary coordinates move. The interpolation is nonzero on a
common neighborhood of the zero coefficient, uniformly in all source
points and times in the interval.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology MeasureTheory
open GP (Coeff vary origin)
open scoped ContDiff Manifold

def target (q : QuaternionPath) : Movie := fun t x => coordinates (im (q t x))
def deform (q : QuaternionPath) (B : Coeff) : QuaternionPath :=
  fun t x => quat (re (q t x)) (vector (vary (target q) B t x))

variable {q : QuaternionPath} {B : Coeff} {t : ℝ} {U : QuaternionPath → Prop}

theorem target_smooth (h : QuaternionLoop q) : Smooth (target q) :=
  coordinates.contMDiff.comp (im_smooth h)

theorem deform_smooth (h : QuaternionLoop q) (B : Coeff) :
    ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry (deform q B)) := by
  have hv := GP.vary_smooth (target_smooth h) B
  exact qt_linear.contMDiff.comp ((re_smooth h).prodMk_space (vector.contMDiff.comp hv))

theorem deform_continuous (h : QuaternionLoop q) :
    Continuous (fun z : (Coeff × ℝ) × S => deform q z.1.1 z.1.2 z.2) :=
  qt_linear.continuous.comp (((re_smooth h).continuous.comp
    (continuous_fst.snd.prodMk continuous_snd)).prodMk
    (vector.continuous.comp (GP.vary_continuous (target_smooth h))))

theorem deform_zero (q : QuaternionPath) : deform q 0 = q := by
  funext t x
  rw [deform,GP.vary_zero,target,vec_coord,quat_eta]

theorem deform_off (q : QuaternionPath) (B : Coeff) (ht : t ∉ Ioo (0:ℝ) 1) :
    deform q B t = q t := by
  funext x
  rw [deform,GP.vary_off _ _ ht,target,vec_coord,quat_eta]

def Small (q : QuaternionPath) (B : Coeff) :=
  ∀ s ∈ interval, ∀ t ∈ interval, ∀ x, blend s (q t x) (deform q B t x) ≠ 0

theorem small_near (h : QuaternionLoop q) : ∀ᶠ B : Coeff in 𝓝 0, Small q B := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  apply uniform_eventual
  intro x
  let A := ((Coeff × ℝ) × ℝ) × S
  have ha : Continuous (fun z : A => q z.1.2 z.2) :=
    h.smooth.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have hb : Continuous (fun z : A => deform q z.1.1.1 z.1.2 z.2) :=
    (deform_continuous h).comp ((continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk continuous_snd)
  have hc : Continuous (fun z : A => blend z.1.1.2 (q z.1.2 z.2) (deform q z.1.1.1 z.1.2 z.2)) :=
    ((continuous_const.sub continuous_fst.fst.snd).smul ha).add
      (continuous_fst.fst.snd.smul hb)
  apply (hc.continuousAt (x := (((0,s),t),x))).eventually_ne
  change blend s (q t x) (deform q 0 t x) ≠ 0
  rw [deform_zero,blend_same]
  exact h.nonzero _ _

theorem perturbed_loop (h : QuaternionLoop q) (hb : Small q B) : QuaternionLoop (deform q B) := by
  refine ⟨deform_smooth h B,?_,?_,?_⟩
  · intro t x
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · simpa only [blend_one] using hb 1 ⟨zero_le_one,le_rfl⟩ t (Ioo_subset_Icc_self ht) x
    rw [deform_off _ _ ht]
    exact h.nonzero _ _
  · intro x; rw [deform_off _ _ (by simp : (0:ℝ) ∉ Ioo (0:ℝ) 1),h.start]
  · intro x; rw [deform_off _ _ (by simp : (1:ℝ) ∉ Ioo (0:ℝ) 1),h.finish]

theorem deform_im (q : QuaternionPath) (B : Coeff) (t : ℝ) (x : S) :
    im (deform q B t x) = vector (vary (target q) B t x) := im_quat _ _

theorem real_hit {x : S} (h : im (deform q B t x) = 0) :
    vary (target q) B t x = 0 :=
  vec_inj (((deform_im _ _ _ _).symm.trans h).trans (map_zero _).symm)

theorem transverse_deform (h : QuaternionLoop q) (hb : Small q B)
    (hr : RegularZero (vary (target q) B)) {z : Place} (hz : z ∈ hits (deform q B)) :
    Transverse (deform q B) z := by
  obtain ⟨i,hi⟩ := GP.atlas z.2
  let p := chartAt P (origin i) z.2
  have hp : param (origin i) p = z.2 := (chartAt P _).left_inv hi
  have hv := GP.vary_smooth (target_smooth h) B
  have hd := (spatial_smooth hv (origin i)).differentiable (by simp) (z.1,p)
  have hin := hr i z.1 (hit_interior (perturbed_loop h hb) hz) p (by rw [hp]; exact real_hit hz.2.2)
  have he : view (deform q B) (origin i) =
      vector ∘ fun w : Chart => vary (target q) B w.1 (param (origin i) w.2) :=
    funext fun _ => deform_im _ _ _ _
  refine ⟨origin i,p,hp,?_⟩
  rw [he,fderiv_comp _ vector.differentiableAt hd,vector.fderiv]
  exact vec_inj.comp hin

theorem generic_deform (h : QuaternionLoop q) (hb : Small q B)
    (hr : RegularZero (vary (target q) B)) (hu : UniqueZero (vary (target q) B)) :
    Generic (deform q B) := by
  have hl := perturbed_loop h hb
  refine ⟨hl,fun _ => transverse_deform h hb hr,?_⟩
  rintro ⟨t,x⟩ hx ⟨s,y⟩ hy (e : t = s)
  subst s
  exact Prod.ext rfl (hu t (hit_interior hl hx) x y (real_hit hx.2.2) (real_hit hy.2.2))

theorem perturb (rules : PulseRules U) (h : QuaternionLoop q) :
    ∃ r, Generic r ∧ (U q ↔ U r) := by
  have hs := target_smooth h
  obtain ⟨B,⟨hr,hu⟩,hb⟩ := Access.small_choice ((single_ae hs).and (double_ae hs)) (small_near h)
  exact ⟨_,generic_deform h hb hr hu,transfer rules h (perturbed_loop h hb) hb⟩

end SphereQ.Loops.Pulse
