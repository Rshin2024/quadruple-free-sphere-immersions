import PulseSingle

/-!
# Introducing an exact based slice between two hit times

A small smooth bump in time contracts a negative-ray-free band toward
the identity. It introduces no new hits and preserves the original
fields on neighborhoods of all counted hits, hence preserves their
derivatives.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology Metric
open scoped ContDiff Manifold

variable {q : QuaternionPath} {U : QuaternionPath → Prop} {a : ℝ} {w : W}

def avoidRay (w : W) := im w = 0 → 0 < re w

theorem ray_blend (h : avoidRay w) {s : ℝ} (hs : s ∈ interval) :
    avoidRay (blend s w identitySpin) := by
  intro he
  rcases hs.2.eq_or_lt with h1|h1
  · subst s
    rw [blend_one,re_one]
    exact zero_lt_one
  rw [blend,map_add,map_smul,map_smul,im_one,smul_zero,add_zero] at he
  have hr := h ((smul_eq_zero.mp he).resolve_left (sub_pos.mpr h1).ne')
  rw [blend,map_add,map_smul,map_smul,re_one,smul_eq_mul,smul_eq_mul,mul_one]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) hr) hs.1

theorem nested (s t : ℝ) (w v : W) :
    blend s w (blend t w v) = blend (s*t) w v := by
  unfold blend
  module

theorem time_mask (h : Generic q) (ha : a ∈ Ioo (0:ℝ) 1) (hn : a ∉ Prod.fst '' hits q) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ t ∈ interval) ∧ φ a = 1 ∧
      (∀ t, φ t ≠ 0 → ∀ x, avoidRay (q t x)) ∧
      (∀ z ∈ hits q, ∀ᶠ t in 𝓝 z.1, φ t = 0) := by
  have ho : Ioo (0:ℝ) 1 ∩ (Prod.fst '' hits q)ᶜ ∈ 𝓝 a :=
    (isOpen_Ioo.inter (h.finite.image Prod.fst).isClosed.isOpen_compl).mem_nhds ⟨ha,hn⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ho
  let φ := fun t => clip (1-(t-a)^2/(δ/2)^2)
  have hp : 0 < (δ/2)^2 := by positivity
  have hoff (t : ℝ) (ht : δ/2 ≤ dist t a) : φ t = 0 := by
    have hh := (sq_le_sq₀ (half_pos hδ).le dist_nonneg).mpr ht
    rw [Real.dist_eq,sq_abs] at hh
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div hp).mpr hh))
  have hs : ContDiff ℝ ∞ φ :=
    clip_smooth.comp (contDiff_const.sub (((contDiff_id.sub contDiff_const).pow 2).div_const _))
  refine ⟨φ,hs,fun _ => clip_range _,by simp [φ],?_,?_⟩
  · intro t ht x hx
    have hlt : dist t a < δ/2 := lt_of_not_ge (fun he => ht (hoff t he))
    obtain ⟨h1,h2⟩ := hd (mem_ball.mpr (hlt.trans (half_lt_self hδ)))
    by_contra! hle
    exact h2 ⟨(t,x),⟨Ioo_subset_Icc_self h1,hle,hx⟩,rfl⟩
  · intro z hz
    have hdist : δ ≤ dist z.1 a := le_of_not_gt fun he =>
      (hd (mem_ball.mpr he)).2 ⟨z,hz,rfl⟩
    have hc : Continuous (fun t => dist t a) := continuous_id.dist continuous_const
    filter_upwards [(hc.tendsto z.1).eventually
      (eventually_gt_nhds ((half_lt_self hδ).trans_le hdist))] with t ht
    exact hoff t ht.le

def paused (φ : ℝ → ℝ) (q : QuaternionPath) : QuaternionPath :=
  fun t x => blend (φ t) (q t x) identitySpin

theorem pause (rules : PulseRules U) (h : Generic q) (ha : a ∈ Ioo (0:ℝ) 1)
    (hn : a ∉ Prod.fst '' hits q) :
    ∃ r, Generic r ∧ hits r = hits q ∧ (∀ x, r a x = identitySpin) ∧ (U q ↔ U r) := by
  obtain ⟨φ,hφ,hb,h1,hp,hf⟩ := time_mask h ha hn
  let r := paused φ q
  have hs : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (fun w : Place => φ w.1) :=
    hφ.contMDiff.comp contMDiff_fst
  have hr : QuaternionLoop r := by
    refine ⟨((contMDiff_const.sub hs).smul h.loop.smooth).add
      (hs.smul (contMDiff_const (c := identitySpin))),?_,?_,?_⟩
    · intro t x
      by_cases ht : φ t = 0
      · simpa [r,paused,ht] using h.loop.nonzero t x
      exact safe_blend (hp t ht x) (hb t)
    · intro x; simp [r,paused,h.loop.start]
    · intro x; simp [r,paused,h.loop.finish]
  have he : hits r = hits q := by
    ext z
    by_cases ht : φ z.1 = 0
    · simp [hits,r,paused,ht]
    exact iff_of_false (fun hz => hz.2.1.not_gt
      (ray_blend (hp z.1 ht z.2) (hb _) hz.2.2))
      (fun hz => hz.2.1.not_gt (hp z.1 ht z.2 hz.2.2))
  have hg : Generic r := by
    refine ⟨hr,?_,by rw [he]; exact h.times⟩
    rw [he]
    intro z hz
    obtain ⟨c,p,hc,hi⟩ := h.trans z hz
    have hh : view r c =ᶠ[𝓝 (z.1,p)] view q c := by
      filter_upwards [(continuous_fst.tendsto (z.1,p)).eventually (hf z hz)] with u hu
      simp [r,view,paused,hu]
    exact ⟨c,p,hc,by rw [hh.fderiv_eq]; exact hi⟩
  refine ⟨r,hg,he,fun x => by simp [r,paused,h1],transfer rules h.loop hr ?_⟩
  intro s hs t _ x
  by_cases ht : φ t = 0
  · simpa [r,paused,ht] using h.loop.nonzero t x
  rw [show r t x = blend (φ t) (q t x) identitySpin from rfl,nested]
  exact safe_blend (hp t ht x) ⟨mul_nonneg hs.1 (hb t).1,
    (mul_le_of_le_one_right hs.1 (hb t).2).trans hs.2⟩

end SphereQ.Loops.Pulse
