import PulseBump
import RoomLinear

/-!
# Matching the derivative at a single negative-axis hit

A positive target change of the three imaginary coordinates is joined
to the identity through invertible matrices. With the derivatives
aligned, the preceding uniform inverse theorem and a single smooth
weight give the comparison with the other field.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open scoped ContDiff Manifold

variable {q r : QuaternionPath} {U : QuaternionPath → Prop} {z : Place} {c : S} {p : P}

theorem matched (rules : PulseRules U) (hq : QuaternionLoop q) (hr : QuaternionLoop r)
    (h1 : hits q = {z}) (h2 : hits r = {z}) (he : param c p = z.2)
    (hd : fderiv ℝ (view q c) (z.1,p) = fderiv ℝ (view r c) (z.1,p))
    (hi : Injective (fderiv ℝ (view q c) (z.1,p))) : U q ↔ U r := by
  have hqz : z ∈ hits q := by rw [h1]; exact mem_singleton _
  have hrz : z ∈ hits r := by rw [h2]; exact mem_singleton _
  have hf : ∀ᶠ w : Place in 𝓝 z, re (q w.1 w.2) < 0 :=
    ((re_smooth hq).continuous.tendsto z).eventually (eventually_lt_nhds (hit_neg hq hqz))
  have hg : ∀ᶠ w : Place in 𝓝 z, re (r w.1 w.2) < 0 :=
    ((re_smooth hr).continuous.tendsto z).eventually (eventually_lt_nhds (hit_neg hr hrz))
  have hu := uniform_hit hq hr he hqz.2.2 hrz.2.2 hd hi
  obtain ⟨β,hβ,hs⟩ := bump (hit_interior hq hqz) (hf.and (hg.and hu))
  have hq' (w) (hw : 0 < β w) := (hs w hw).1
  have hr' (w) (hw : 0 < β w) := (hs w hw).2.1
  rw [shrink_link rules hβ hq h1 hq',shrink_link rules hβ hr h2 hr']
  apply transfer rules (localized_loop hβ hq h1 hq') (localized_loop hβ hr h2 hr')
  intro s hst t _ x
  rcases (hβ.bounds (t,x)).1.eq_or_lt with hb|hb
  · rw [localized_off β q (w := (t,x)) hb.symm,localized_off β r (w := (t,x)) hb.symm,blend_same]
    exact one_ne
  intro hzero
  have him := congrArg im hzero
  rw [blend,map_add,map_smul,map_smul,localized,localized,im_quat,im_quat,map_zero,
    smul_comm (1-s),smul_comm s,← smul_add] at him
  have hz := (hs (t,x) hb).2.2 s hst ((smul_eq_zero.mp him).resolve_left hb.ne')
  have hre := congrArg re hzero
  rw [blend,map_add,map_smul,map_smul,localized,localized,re_quat,re_quat,map_zero,
    ← add_smul,sub_add_cancel,one_smul,hz,hβ.center] at hre
  norm_num at hre

def transform (A : Mat) (q : QuaternionPath) (t : ℝ) (x : S) :=
  quat (re (q t x)) (A (im (q t x)))

theorem transform_nonzero (hq : QuaternionLoop q) {A : Mat} (hi : Injective A) (t : ℝ) (x : S) :
    transform A q t x ≠ 0 := by
  apply quat_ne
  intro he hr
  exact hq.nonzero t x (parts_zero hr (hi (he.trans (map_zero A).symm)))

theorem transform_loop (hq : QuaternionLoop q) {A : Mat} (hi : Injective A) :
    QuaternionLoop (transform A q) := by
  refine ⟨qt_linear.contMDiff.comp ((re_smooth hq).prodMk_space
    (A.contMDiff.comp (im_smooth hq))),transform_nonzero hq hi,?_,?_⟩
  · intro x; simp [transform,hq.start,qt_identity]
  · intro x; simp [transform,hq.finish,qt_identity]

theorem transform_hits (q : QuaternionPath) {A : Mat} (hi : Injective A) :
    hits (transform A q) = hits q := by
  ext z
  have he : A (im (q z.1 z.2)) = 0 ↔ im (q z.1 z.2) = 0 :=
    ⟨fun h => hi (h.trans (map_zero A).symm),fun h => by rw [h,map_zero]⟩
  simp only [hits,Set.mem_ofPred_eq,transform,re_quat,im_quat,he]

theorem transform_derivative (hq : QuaternionLoop q) (A : Mat) (c : S) (w : Chart) :
    fderiv ℝ (view (transform A q) c) w = A.comp (fderiv ℝ (view q c) w) := by
  have he : view (transform A q) c = A ∘ view q c := funext fun _ => im_quat _ _
  rw [he,fderiv_comp _ A.differentiableAt ((view_smooth hq c).differentiable (by simp) _),
    A.fderiv]

theorem transform_link (hq : QuaternionLoop q) {A : Mat} (ha : 0 < A.det) :
    Linked (transform A q) q := by
  obtain ⟨G,hs,hi,h0,h1⟩ := Rooms.positive_path ha
  have hφ : ContMDiff Box Scene ∞ (fun z : Params × S => (z.1.2,z.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have hg : ContMDiff Box 𝓘(ℝ,Mat) ∞ (fun z : Params × S => G z.1.1) :=
    hs.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
  refine ⟨fun z => transform (G z.1.1) q z.1.2 z.2,qt_linear.contMDiff.comp
    (((re_smooth hq).comp hφ).prodMk_space (hg.clm_apply ((im_smooth hq).comp hφ))),
    fun z => transform_nonzero hq (hi _) _ _,?_,?_,?_,?_⟩
  · simp [h0]
  · simp [h1,transform]
  · simp [transform,hq.start,qt_identity]
  · simp [transform,hq.finish,qt_identity]

theorem positive_match (rules : PulseRules U) (hq : QuaternionLoop q) (hr : QuaternionLoop r)
    (h1 : hits q = {z}) (h2 : hits r = {z}) (he : param c p = z.2)
    (hi : Injective (fderiv ℝ (view q c) (z.1,p))) {A : Mat} (ha : 0 < A.det)
    (hd : A.comp (fderiv ℝ (view q c) (z.1,p)) = fderiv ℝ (view r c) (z.1,p)) :
    U q ↔ U r := by
  have hn := Orthogonalize.injective_of_pos ha
  have h := transform_loop hq hn
  have hl := transform_link hq ha
  have hqr : U q ↔ U (transform A q) :=
    ⟨rules.change hq h (flip_link hl),rules.change h hq hl⟩
  rw [hqr]
  apply matched rules h hr ((transform_hits q hn).trans h1) h2 he
  · rw [transform_derivative hq,hd]
  rw [transform_derivative hq]
  exact hn.comp hi

end SphereQ.Loops.Pulse
