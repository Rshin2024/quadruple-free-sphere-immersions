import LobesSplit

/-!
# Two mixed spheres

The two models agree on a full band. Each mixed map uses one half of
each model, and the sign of its first coordinate separates the halves.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function Filter Topology
open scoped Manifold ContDiff

def mix (F G : Map) : Map := fun x => if 0 ≤ lat x then F x else G x
def firstMixed := mix smoothMap splitMap
def secondMixed := mix splitMap smoothMap

variable {F G : Map} {x : S}

theorem imm_of_germs (h : ∀ x, ∃ G : Map, Imm G ∧ F =ᶠ[𝓝 x] G) : Imm F := by
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ F := by
    intro x
    obtain ⟨G,hG,he⟩ := h x
    exact (hG.1 x).congr_of_eventuallyEq he
  refine ⟨hs,fun x => (inj_iff F x (hs x)).mpr ?_⟩
  obtain ⟨G,hG,he⟩ := h x
  have ht : Tendsto (param x) (𝓝 (ctr x)) (𝓝 x) := by
    simpa only [param_center] using (param_smooth x).continuous.tendsto (ctr x)
  have hh : F ∘ param x =ᶠ[𝓝 (ctr x)] G ∘ param x := ht.eventually he
  change Injective (fderiv ℝ (F ∘ param x) (ctr x))
  rw [hh.fderiv_eq]
  exact (inj_iff G x (hG.1 x)).mp (hG.2 x)

theorem mix_left (G : Map) (h : 0 ≤ lat x) : mix F G x = F x := if_pos h

theorem mix_right (F : Map) (h : lat x < 0) : mix F G x = G x := if_neg h.not_ge

theorem mix_low (hb : ∀ x, |lat x| ≤ 1/4 → F x = G x)
    (h : lat x ≤ 1/4) : mix F G x = G x := by
  rw [mix]
  split
  · rename_i hh
    exact hb x (by rw [abs_of_nonneg hh]; exact h)
  rfl

theorem mix_high (hb : ∀ x, |lat x| ≤ 1/4 → F x = G x)
    (h : -1/4 ≤ lat x) : mix F G x = F x := by
  rw [mix]
  split
  · rfl
  rename_i hh
  exact (hb x (by rw [abs_of_neg (lt_of_not_ge hh)]; linarith)).symm

theorem mix_imm (hf : Imm F) (hg : Imm G) (hb : ∀ x, |lat x| ≤ 1/4 → F x = G x) :
    Imm (mix F G) := by
  apply imm_of_germs
  intro x
  rcases lt_or_ge (0:ℝ) (lat x) with h|h
  · refine ⟨F,hf,?_⟩
    filter_upwards [(lat_cont.tendsto x).eventually (eventually_gt_nhds h)] with y hy
    exact mix_left _ hy.le
  have hx : lat x < 1/4 := by linarith
  refine ⟨G,hg,?_⟩
  filter_upwards [(lat_cont.tendsto x).eventually (eventually_lt_nhds hx)] with y hy
  exact mix_low hb hy.le

def Separated (F : Map) : Prop :=
  (∀ x, 0 ≤ lat x → (F x).1 ≤ -(lat x)/4) ∧ (∀ x, lat x < 0 → 0 < (F x).1)

theorem split_separated : Separated splitMap := by
  have h (x : S) : lat x ^ 2 - 5/4 ≤ -1/4 := by linarith [lat_sq x]
  constructor
  · intro x hx
    change lat x * (lat x ^ 2 - 5/4) ≤ _
    linarith [mul_le_mul_of_nonneg_left (h x) hx]
  exact fun x hx => mul_pos_of_neg_of_neg hx (show lat x ^ 2 - 5/4 < 0 by linarith [h x])

theorem smooth_separated : Separated smoothMap := by
  have h (x : S) : term (lat x) - 5/4 ≤ -1/4 := by linarith [(term_bounds (lat x)).2]
  constructor
  · intro x hx
    change lat x * (term (lat x) - 5/4) ≤ _
    linarith [mul_le_mul_of_nonneg_left (h x) hx]
  exact fun x hx => mul_pos_of_neg_of_neg hx (show term (lat x) - 5/4 < 0 by linarith [h x])

theorem mix_separated (hf : Separated F) (hg : Separated G) : Separated (mix F G) :=
  ⟨fun x hx => by rw [mix_left _ hx]; exact hf.1 x hx,
   fun x hx => by rw [mix_right _ hx]; exact hg.2 x hx⟩

theorem mix_free (hf : Free F) (hg : Free G) (hs : Separated F) (ht : Separated G) :
    Free (mix F G) := by
  rintro Y p ⟨hi,he⟩
  have hm := mix_separated hs ht
  rcases le_or_gt Y.1 0 with h|h
  · apply hf Y p
    refine ⟨hi,fun i => ?_⟩
    have hp : 0 ≤ lat (p i) := by
      by_contra! hn
      have hh := hm.2 (p i) hn
      rw [he] at hh
      exact h.not_gt hh
    exact (mix_left G hp).symm.trans (he i)
  apply hg Y p
  refine ⟨hi,fun i => ?_⟩
  have hp : lat (p i) < 0 := by
    by_contra! hn
    have hh := hm.1 (p i) hn
    rw [he] at hh
    linarith
  exact (mix_right F hp).symm.trans (he i)

theorem first_good : Good univ firstMixed :=
  ⟨mix_imm smooth_good.imm split_good.imm (fun _ => band),
    mix_free smooth_good.free split_good.free smooth_separated split_separated,fun _ => mem_univ _⟩

theorem second_good : Good univ secondMixed :=
  ⟨mix_imm split_good.imm smooth_good.imm (fun _ h => (band h).symm),
    mix_free split_good.free smooth_good.free split_separated smooth_separated,fun _ => mem_univ _⟩

theorem first_low (h : lat x ≤ 1/4) : firstMixed x = splitMap x :=
  mix_low (fun _ => band) h
theorem second_low (h : lat x ≤ 1/4) : secondMixed x = smoothMap x :=
  mix_low (fun _ h => (band h).symm) h

theorem first_high (h : -1/4 ≤ lat x) : firstMixed x = smoothMap x :=
  mix_high (fun _ => band) h
theorem second_high (h : -1/4 ≤ lat x) : secondMixed x = splitMap x :=
  mix_high (fun _ h => (band h).symm) h

theorem first_separated : Separated firstMixed := mix_separated smooth_separated split_separated

end SphereQ.Lobes
