import LobesBlend

/-!
# General two-turn meridians

The positions and shapes of the two turns can vary independently.
Only the interval [-1,1] of actual source latitudes is tested. The
radial speed has opposite signs at the two axial critical points.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function Filter Topology
open scoped ContDiff Manifold

def ValidTurns (l r : ℝ) := -1 < l ∧ l < r ∧ r < 1

structure TwoTurns (A B : ℝ → ℝ) (l r : ℝ) : Prop where
  order : ValidTurns l r
  axial : ContDiff ℝ ∞ A
  radial : ContDiff ℝ ∞ B
  positive : ∀ s ∈ Icc (-1:ℝ) 1, 0 < B s
  left : ∀ s ∈ Ioo (-1:ℝ) l, 0 < deriv A s
  middle : ∀ s ∈ Ioo l r, deriv A s < 0
  right : ∀ s ∈ Ioo r 1, 0 < deriv A s
  down : slope B l < 0
  up : 0 < slope B r

variable {A B C D' : ℝ → ℝ} {l r s : ℝ}

namespace TwoTurns
variable (h : TwoTurns A B l r)
include h

theorem rank_at (hs : s ∈ Icc (-1:ℝ) 1) (hz : deriv A s = 0) : slope B s ≠ 0 := by
  rcases hs.1.eq_or_lt with he|hl
  · have hb := h.positive s hs
    rw [slope,← he]
    simp
    exact (he ▸ hb).ne'
  rcases hs.2.eq_or_lt with he|hr
  · have hb := h.positive s hs
    rw [slope,he]
    simp
    exact (he ▸ hb).ne'
  rcases lt_trichotomy s l with h1|h1|h1
  · exact ((h.left _ ⟨hl,h1⟩).ne' hz).elim
  · subst s; exact h.down.ne
  rcases lt_trichotomy s r with h2|h2|h2
  · exact ((h.middle _ ⟨h1,h2⟩).ne hz).elim
  · subst s; exact h.up.ne'
  exact ((h.right _ ⟨h2,hr⟩).ne' hz).elim

theorem immersion : Imm (revolve A B) := by
  have hs := revolve_smooth h.axial h.radial
  refine ⟨hs,fun x => (inj_iff _ _ (hs x)).mpr ?_⟩
  have hi := (inj_iff _ x (outward_regular.1 x)).mp (outward_regular.2 x)
  have hg := (stereo_deriv outward_regular.1 x).differentiableAt (by simp)
  change Injective (fderiv ℝ (profile A B ∘ outward ∘ param x) (ctr x))
  rw [fderiv_comp _ ((profile_smooth h.axial h.radial).differentiable (by simp) _) hg]
  apply (injective_iff_map_eq_zero _).mpr
  intro v he
  let V := fderiv ℝ (outward ∘ param x) (ctr x) v
  have hd : fderiv ℝ (profile A B) (outward x) V = 0 := by
    have hh : fderiv ℝ (profile A B) (outward (param x (ctr x))) V = 0 := he
    rwa [param_center] at hh
  rw [profile_derivative h.axial h.radial] at hd
  have hv := Attachments.tangent_radial (param_smooth x) (ctr x) v
  rw [param_center] at hv
  exact hi ((speed_kernel (unit_sq x) hv (h.positive _ (lat_bounds x))
    (h.rank_at (lat_bounds x)) hd).trans (map_zero _).symm)

theorem left_mono : StrictMonoOn A (Icc (-1:ℝ) l) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.axial.continuous.continuousOn
    (fun _ hs => h.left _ (by rwa [interior_Icc] at hs))

theorem middle_mono : StrictAntiOn A (Icc l r) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.axial.continuous.continuousOn
    (fun _ hs => h.middle _ (by rwa [interior_Icc] at hs))

theorem right_mono : StrictMonoOn A (Icc r 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.axial.continuous.continuousOn
    (fun _ hs => h.right _ (by rwa [interior_Icc] at hs))

def segment (l r s : ℝ) : Fin 3 := if s ≤ l then 0 else if s ≤ r then 1 else 2

theorem segment_unique {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (he : A s = A t) (hc : segment l r s = segment l r t) : s = t := by
  unfold segment at hc
  split_ifs at hc with h1 h2 h3 h4 h5
  all_goals first
    | contradiction
    | exact h.left_mono.injOn ⟨hs.1,by linarith⟩ ⟨ht.1,by linarith⟩ he
    | exact h.middle_mono.injOn ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ he
    | exact h.right_mono.injOn ⟨by linarith,hs.2⟩ ⟨by linarith,ht.2⟩ he

theorem free : Free (revolve A B) := by
  rintro Y p ⟨hp,he⟩
  have hi : Injective (fun j => segment l r (lat (p j))) := by
    intro i j hij
    have hh := (he i).trans (he j).symm
    have hm := h.segment_unique (lat_bounds (p i)) (lat_bounds (p j)) (congrArg Prod.fst hh) hij
    have hv : B (lat (p i)) • (outward (p i)).2 = B (lat (p j)) • (outward (p j)).2 :=
      congrArg Prod.snd hh
    rw [← hm] at hv
    exact hp (outward_inj (Prod.ext hm (smul_right_injective _
      (h.positive _ (lat_bounds (p i))).ne' hv)))
  have hh := Fintype.card_le_of_injective _ hi
  simp at hh

theorem good : Good univ (revolve A B) := ⟨h.immersion,h.free,fun _ => mem_univ _⟩

end TwoTurns

def interpolate (A C : ℝ → ℝ) (t s : ℝ) :=
  (1-Real.smoothTransition t) * A s + Real.smoothTransition t * C s

theorem interpolate_smooth (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (uncurry (interpolate A C)) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub (hs.comp contDiff_fst)).mul (hA.comp contDiff_snd)).add
    ((hs.comp contDiff_fst).mul (hC.comp contDiff_snd))

theorem interpolate_deriv (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) (s t : ℝ) :
    deriv (interpolate A C t) s = MarkedProfile.mix (Real.smoothTransition t) (deriv A s) (deriv C s) :=
  MarkedProfile.deriv_mix hA.contDiffAt hC.contDiffAt

theorem interpolate_slope (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) (s t : ℝ) :
    slope (interpolate A C t) s = MarkedProfile.mix (Real.smoothTransition t) (slope A s) (slope C s) := by
  unfold slope
  rw [interpolate_deriv hA hC]
  unfold interpolate MarkedProfile.mix
  ring

theorem interpolate_neg {u v : ℝ} (t : ℝ) (hu : u < 0) (hv : v < 0) :
    MarkedProfile.mix (Real.smoothTransition t) u v < 0 := by
  have hp := MarkedProfile.mix_pos (show Real.smoothTransition t ∈ Icc (0:ℝ) 1 from
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) (neg_pos.mpr hu) (neg_pos.mpr hv)
  unfold MarkedProfile.mix at hp ⊢
  linarith

theorem TwoTurns.interpolate (h : TwoTurns A B l r) (h' : TwoTurns C D' l r) (t : ℝ) :
    TwoTurns (Lobes.interpolate A C t) (Lobes.interpolate B D' t) l r := by
  have ht : Real.smoothTransition t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  refine ⟨h.order,(interpolate_smooth h.axial h'.axial).comp
    (f := Prod.mk t) (contDiff_const.prodMk contDiff_id),
    (interpolate_smooth h.radial h'.radial).comp
      (f := Prod.mk t) (contDiff_const.prodMk contDiff_id),
    fun s hs => MarkedProfile.mix_pos ht (h.positive s hs) (h'.positive s hs),
    ?_,?_,?_,?_,?_⟩
  · intro s hs
    rw [interpolate_deriv h.axial h'.axial]
    exact MarkedProfile.mix_pos ht (h.left _ hs) (h'.left _ hs)
  · intro s hs
    rw [interpolate_deriv h.axial h'.axial]
    exact interpolate_neg t (h.middle _ hs) (h'.middle _ hs)
  · intro s hs
    rw [interpolate_deriv h.axial h'.axial]
    exact MarkedProfile.mix_pos ht (h.right _ hs) (h'.right _ hs)
  · rw [interpolate_slope h.radial h'.radial]
    exact interpolate_neg t h.down h'.down
  · rw [interpolate_slope h.radial h'.radial]
    exact MarkedProfile.mix_pos ht h.up h'.up

theorem TwoTurns.join (h : TwoTurns A B l r) (h' : TwoTurns C D' l r) :
    Joined univ (revolve A B) (revolve C D') := by
  refine ⟨_,⟨movie_smooth (interpolate_smooth h.axial h'.axial)
    (interpolate_smooth h.radial h'.radial),fun t => (h.interpolate h' t).good⟩,?_,?_⟩
  · funext x
    simp [revolve,profile,Lobes.interpolate,Real.smoothTransition.zero]
  · funext x
    simp [revolve,profile,Lobes.interpolate,Real.smoothTransition.one]

end SphereQ.Lobes
