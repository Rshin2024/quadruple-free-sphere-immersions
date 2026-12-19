import PulseLocal

/-!
# Localizing a quaternion field at one hit

Multiply the imaginary part by a compactly localized weight and use
1−2β for the real part. The resulting path equals the based value away
from the support. One common weight works for two matched derivatives.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology Metric
open scoped ContDiff Manifold

variable {z : Place} {q r : QuaternionPath} {U : QuaternionPath → Prop}

def gauge (z w : Place) := (w.1-z.1)^2 + ‖w.2.val-z.2.val‖^2

theorem gauge_smooth (z : Place) : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (gauge z) := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => (t-z.1)^2) := by fun_prop
  have hx : ContDiff ℝ ∞ (fun v : V => ‖v-z.2.val‖^2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (ht.contMDiff.comp contMDiff_fst).add
    ((hx.contMDiff.comp unit_smooth).comp contMDiff_snd)

theorem gauge_distance (z w : Place) : dist w z ^ 2 ≤ gauge z w := by
  rw [Prod.dist_eq,Real.dist_eq,Subtype.dist_eq,dist_eq_norm,gauge]
  rcases le_total |w.1-z.1| ‖w.2.val-z.2.val‖ with h|h
  · rw [max_eq_right h]; linarith [sq_nonneg (w.1-z.1)]
  rw [max_eq_left h,sq_abs]
  linarith [sq_nonneg ‖w.2.val-z.2.val‖]

structure Bump (z : Place) (β : Place → ℝ) : Prop where
  smooth : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ β
  bounds : ∀ w, β w ∈ interval
  center : β z = 1
  interior : ∀ w, 0 < β w → w.1 ∈ Ioo (0:ℝ) 1

theorem bump {D₀ : Place → Prop} (ht : z.1 ∈ Ioo (0:ℝ) 1)
    (hn : ∀ᶠ w in 𝓝 z, D₀ w) :
    ∃ β, Bump z β ∧ ∀ w, 0 < β w → D₀ w := by
  have htime : ∀ᶠ w in 𝓝 z, w.1 ∈ Ioo (0:ℝ) 1 :=
    (continuous_fst.tendsto z).eventually_mem (isOpen_Ioo.mem_nhds ht)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (htime.and hn)
  let g := fun s : ℝ => clip (1-s/δ^2)
  let β := g ∘ gauge z
  have hg : ContDiff ℝ ∞ g :=
    clip_smooth.comp (contDiff_const.sub (contDiff_id.div_const _))
  have h (w : Place) (hw : 0 < β w) : dist w z < δ := by
    by_contra! h'
    have hh := ((sq_le_sq₀ hδ.le dist_nonneg).mpr h').trans (gauge_distance z w)
    have he : 1-gauge z w/δ^2 ≤ 0 :=
      sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hδ)).mpr hh)
    exact hw.ne' (Real.smoothTransition.zero_of_nonpos he)
  refine ⟨β,⟨hg.contMDiff.comp (gauge_smooth z),fun _ => clip_range _,?_,
    fun _ hw => (hd (h _ hw)).1⟩,fun _ hw => (hd (h _ hw)).2⟩
  simp [β,g,gauge]

def localized (β : Place → ℝ) (q : QuaternionPath) (t : ℝ) (x : S) :=
  quat (1-2*β (t,x)) (β (t,x) • im (q t x))

variable {β : Place → ℝ}

theorem localized_smooth (h : Bump z β) (hq : QuaternionLoop q) :
    ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry (localized β q)) :=
  qt_linear.contMDiff.comp
    ((((show ContDiff ℝ ∞ (fun s : ℝ => 1-2*s) by fun_prop).contMDiff).comp h.smooth).prodMk_space
      (h.smooth.smul (im_smooth hq)))

theorem localized_off (β : Place → ℝ) (q : QuaternionPath) {w : Place} (h : β w = 0) :
    localized β q w.1 w.2 = identitySpin := by
  simp [localized,h,qt_identity]

theorem Bump.off (h : Bump z β) {w : Place} (ht : w.1 ∉ Ioo (0:ℝ) 1) : β w = 0 :=
  le_antisymm (le_of_not_gt (fun he => ht (h.interior w he))) (h.bounds _).1

theorem localized_loop (h : Bump z β) (hq : QuaternionLoop q) (hh : hits q = {z})
    (he : ∀ w, 0 < β w → re (q w.1 w.2) < 0) : QuaternionLoop (localized β q) := by
  refine ⟨localized_smooth h hq,?_,?_,?_⟩
  · intro t x
    apply quat_ne
    intro hz
    rcases (h.bounds (t,x)).1.eq_or_lt with hb|hb
    · rw [← hb,mul_zero,sub_zero]; exact one_ne_zero
    have hx := (smul_eq_zero.mp hz).resolve_left hb.ne'
    have hmem : (t,x) ∈ hits q := ⟨Ioo_subset_Icc_self (h.interior _ hb),(he _ hb).le,hx⟩
    rw [hh,mem_singleton_iff] at hmem
    rw [hmem,h.center]; norm_num
  · intro x
    exact localized_off β q (w := (0,x)) (h.off (by simp))
  · intro x
    exact localized_off β q (w := (1,x)) (h.off (by simp))

theorem shrink_link (rules : PulseRules U) (h : Bump z β) (hq : QuaternionLoop q)
    (hh : hits q = {z}) (he : ∀ w, 0 < β w → re (q w.1 w.2) < 0) :
    U q ↔ U (localized β q) := by
  apply transfer rules hq (localized_loop h hq hh he)
  intro s hs t ht x
  rcases (h.bounds (t,x)).1.eq_or_lt with hb|hb
  · rw [localized_off β q (w := (t,x)) hb.symm]
    apply safe_blend _ hs
    intro him
    by_contra! hn
    have hmem : (t,x) ∈ hits q := ⟨ht,hn,him⟩
    rw [hh,mem_singleton_iff] at hmem
    rw [hmem,h.center] at hb
    exact zero_ne_one hb
  intro hz
  have hi := congrArg im hz
  rw [blend,map_add,map_smul,map_smul,localized,im_quat,smul_smul,← add_smul,map_zero] at hi
  have hp : 0 < 1-s+s*β (t,x) := by
    rcases hs.1.eq_or_lt with h0|h0
    · rw [← h0]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h0 hb)
  have him := (smul_eq_zero.mp hi).resolve_left hp.ne'
  have hr := he _ hb
  have hmem : (t,x) ∈ hits q := ⟨ht,hr.le,him⟩
  rw [hh,mem_singleton_iff] at hmem
  have hl := congrArg re hz
  rw [blend,map_add,map_smul,map_smul,localized,re_quat,smul_eq_mul,smul_eq_mul,
    map_zero,hmem,h.center] at hl
  change re (q t x) < 0 at hr
  have hneg := MarkedProfile.mix_pos hs (neg_pos.mpr hr) (one_pos : (0:ℝ) < 1)
  unfold MarkedProfile.mix at hneg
  linarith

end SphereQ.Loops.Pulse
