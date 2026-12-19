import PulseBasics

/-!
# Smooth relative deformations and time changes

Clipping both parameters by a smooth transition allows the nonvanishing
check to be made on the unit square. The comparisons with the unclipped
paths use actual smooth changes of time.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open scoped Manifold ContDiff

variable {q r : QuaternionPath} {U : QuaternionPath → Prop}

def clip := Real.smoothTransition

theorem clip_smooth : ContDiff ℝ ∞ clip := Real.smoothTransition.contDiff
@[simp] theorem clip_zero : clip 0 = 0 := Real.smoothTransition.zero
@[simp] theorem clip_one : clip 1 = 1 := Real.smoothTransition.one
theorem clip_range (t : ℝ) : clip t ∈ interval :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem flip_link (h : Linked q r) : Linked r q := by
  obtain ⟨H,hs,hn,hl,hr,h0,h1⟩ := h
  have hφ : ContMDiff Box Box ∞ (fun z : Params × S => ((1-z.1.1,z.1.2),z.2)) :=
    ((contMDiff_const.sub (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
  exact ⟨_,hs.comp hφ,fun _ => hn _,by simp [hr],by simp [hl],fun s x => h0 (1-s) x,fun s x => h1 (1-s) x⟩

theorem link_time (h : QuaternionLoop q) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Linked q (q ∘ φ) := by
  let ρ := fun z : Params => (1-z.1)*z.2+z.1*φ z.2
  have hρ : ContMDiff Square 𝓘(ℝ,ℝ) ∞ ρ :=
    ((contMDiff_const.sub contMDiff_fst).smul contMDiff_snd).add
      (contMDiff_fst.smul (hφ.contMDiff.comp contMDiff_snd))
  have hm : ContMDiff Box Scene ∞ (fun z : Params × S => (ρ z.1,z.2)) :=
    (hρ.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨_,h.smooth.comp hm,fun _ => h.nonzero _ _,?_,?_,?_,?_⟩
  · simp [ρ]
  · simp [ρ]
  · simp [ρ,h0,h.start]
  · simp [ρ,h1,h.finish]

theorem transfer_time (rules : PulseRules U) (h : QuaternionLoop q) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    U q ↔ U (q ∘ φ) :=
  ⟨rules.change h (retimed h hφ h0 h1) (link_time h hφ h0 h1),
    rules.change (retimed h hφ h0 h1) h (flip_link (link_time h hφ h0 h1))⟩

theorem transfer_square (rules : PulseRules U) (hq : QuaternionLoop q) (hr : QuaternionLoop r)
    {H : Params × S → W} (hs : ContMDiff Box 𝓘(ℝ,W) ∞ H)
    (hn : ∀ s ∈ interval, ∀ t ∈ interval, ∀ x, H ((s,t),x) ≠ 0)
    (hl : ∀ t x, H ((0,t),x) = q t x) (he : ∀ t x, H ((1,t),x) = r t x)
    (h0 : ∀ s x, H ((s,0),x) = identitySpin)
    (h1 : ∀ s x, H ((s,1),x) = identitySpin) :
    U q ↔ U r := by
  rw [transfer_time rules hq clip_smooth clip_zero clip_one,
    transfer_time rules hr clip_smooth clip_zero clip_one]
  have hφ : ContMDiff Box Box ∞ (fun z : Params × S => ((clip z.1.1,clip z.1.2),z.2)) :=
    ((clip_smooth.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
      (clip_smooth.contMDiff.comp (contMDiff_snd.comp contMDiff_fst))).prodMk contMDiff_snd
  have h : Linked (q ∘ clip) (r ∘ clip) := by
    refine ⟨_,hs.comp hφ,fun _ => hn _ (clip_range _) _ (clip_range _) _,?_,?_,?_,?_⟩
    · simp [hl]
    · simp [he]
    · simp [h0]
    · simp [h1]
  have hq' := retimed hq clip_smooth clip_zero clip_one
  have hr' := retimed hr clip_smooth clip_zero clip_one
  exact ⟨rules.change hq' hr' h,rules.change hr' hq' (flip_link h)⟩

def blend (s : ℝ) (v w : W) := (1-s) • v + s • w

@[simp] theorem blend_zero (v w : W) : blend 0 v w = v := by simp [blend]
@[simp] theorem blend_one (v w : W) : blend 1 v w = w := by simp [blend]
@[simp] theorem blend_same (s : ℝ) (v : W) : blend s v v = v := by
  rw [blend,← add_smul,sub_add_cancel,one_smul]

theorem smooth_blend (hq : QuaternionLoop q) (hr : QuaternionLoop r) :
    ContMDiff Box 𝓘(ℝ,W) ∞ (fun z : Params × S => blend z.1.1 (q z.1.2 z.2) (r z.1.2 z.2)) := by
  have hs : ContMDiff Box 𝓘(ℝ,ℝ) ∞ (fun z : Params × S => z.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hφ : ContMDiff Box Scene ∞ (fun z : Params × S => (z.1.2,z.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  exact ((contMDiff_const.sub hs).smul (hq.smooth.comp hφ)).add
    (hs.smul (hr.smooth.comp hφ))

theorem transfer (rules : PulseRules U) (hq : QuaternionLoop q) (hr : QuaternionLoop r)
    (hn : ∀ s ∈ interval, ∀ t ∈ interval, ∀ x, blend s (q t x) (r t x) ≠ 0) :
    U q ↔ U r :=
  transfer_square rules hq hr (smooth_blend hq hr) hn
    (fun _ _ => blend_zero _ _) (fun _ _ => blend_one _ _)
    (by simp [hq.start,hr.start]) (by simp [hq.finish,hr.finish])

theorem safe_blend {w : W} (hp : im w = 0 → 0 < re w)
    {s : ℝ} (hs : s ∈ interval) : blend s w identitySpin ≠ 0 := by
  intro hz
  rcases hs.2.eq_or_lt with h|h
  · subst s
    rw [blend_one] at hz
    exact one_ne hz
  have hi := congrArg im hz
  rw [blend,map_add,map_smul,map_smul,im_one,smul_zero,add_zero,map_zero] at hi
  have he := (smul_eq_zero.mp hi).resolve_left (sub_pos.mpr h).ne'
  have hh := congrArg re hz
  rw [blend,map_add,map_smul,map_smul,re_one,map_zero,smul_eq_mul,smul_eq_mul,mul_one] at hh
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (hp he)) hs.1).ne' hh

theorem avoid (rules : PulseRules U) (hq : QuaternionLoop q) (hn : hits q = ∅) : U q := by
  apply (transfer rules hq still_loop ?_).mpr rules.constant
  intro s hs t ht x
  apply safe_blend _ hs
  intro he
  by_contra! hh
  have hx : (t,x) ∈ hits q := ⟨ht,hh,he⟩
  rw [hn] at hx
  exact hx.elim

end SphereQ.Loops.Pulse
