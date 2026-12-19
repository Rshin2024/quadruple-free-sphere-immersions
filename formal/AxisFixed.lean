import AxisSetup

/-! # Fixed collars, moving feet, and the two fixed ends in time -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A : Curves}

theorem ray_speed (Q : ℝ → Ambient) (t : ℝ) (i : J) (q : ℝ) :
    deriv (ray Q i t) q ≠ 0 := by
  have ht : HasDerivAt (fun s : ℝ => s • direction i) (direction i) q :=
    ((hasDerivAt_id' q).smul_const _).congr_deriv (one_smul _ _)
  have hu := (((Q t).smooth.differentiable (by simp) (q • direction i)).hasFDerivAt
    ).comp_hasDerivAt_of_eq q ht rfl
  change deriv ((Q t).toWorld ∘ (fun s : ℝ => s • direction i)) q ≠ 0
  rw [hu.deriv]
  exact fun e => dir_nonzero i ((Q t).forward.rank _ (e.trans (map_zero _).symm))

theorem ray_misses (Q : ℝ → Ambient) (t : ℝ) (i : J) (hq : 0 < q) :
    ray Q i t q ≠ origin Q t :=
  fun e => smul_ne_zero hq.ne' (dir_nonzero i) ((Q t).forward.inj e)

theorem Setup.clear (h : Setup u f K g N F Q a r) (hu : IsOpen u) :
    ∃ δ > (0:ℝ), ∀ q ∈ Icc 0 δ, ∀ i t, t ∈ I →
      ray Q i t q ∈ u ∧ ∀ x, F t x ≠ ray Q i t q := by
  have hs : ∀ᶠ q in 𝓝 (0:ℝ), ∀ i t, t ∈ I →
      ray Q i t q ∈ u ∧ ∀ x, F t x ≠ ray Q i t q := by
    apply eventually_all.mpr
    intro i
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hr : Continuous (fun z : ℝ × ℝ => ray Q i z.2 z.1) :=
      (h.ray_smooth i).continuous.comp (f:=Prod.swap) (continuous_snd.prodMk continuous_fst)
    have he : ray Q i t 0 = origin Q t := by simp [ray,origin]
    apply Eventually.and
    · exact (hr.tendsto (0,t)).eventually_mem (hu.mem_nhds (he.symm ▸ h.rooms.inside t ht))
    apply uniform_eventual
    intro x
    have hm : Continuous (fun z : (ℝ × ℝ) × S => F z.1.2 z.2 - ray Q i z.1.2 z.1.1) :=
      (h.rooms.allowed.smooth.cont.comp (continuous_fst.snd.prodMk continuous_snd)).sub
        (hr.comp continuous_fst)
    have hn : F t x - ray Q i t 0 ≠ 0 := by
      rw [he]
      exact sub_ne_zero.mpr (h.rooms.away _ ht _)
    filter_upwards [(hm.tendsto ((0,t),x)).eventually (eventually_ne_nhds hn)]
      with z hz
    exact sub_ne_zero.mp hz
  obtain ⟨δ,hδ,hc⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨δ/2,half_pos hδ,fun q hq => hc ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hq.1]
  exact hq.2.trans_lt (half_lt_self hδ)

theorem Setup.sites (h : Setup u f K g N F Q a r) (i : J) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (Attachments.sites a i) :=
  (h.feet.smooth i).comp (f:=fun t => (t,0)) (contDiff_id.prodMk contDiff_const).contMDiff

theorem Setup.distinct (h : Setup u f K g N F Q a r) (ht : t ∈ I) :
    Injective (fun i => Attachments.sites a i t) := by
  intro i j he
  have hz : ‖(0:P)‖ ≤ r := by simpa using h.feet.positive.le
  exact (h.feet.disjoint _ ht i _ j _ hz hz he).1

theorem Setup.tip_smooth (h : Setup u f K g N F Q a r) (i : J) :
    ContDiff ℝ ∞ (tip a F i) :=
  (h.rooms.allowed.smooth.comp (contMDiff_id.prodMk (h.sites i))).contDiff

theorem Setup.start_tip (h : Setup u f K g N F Q a r) (i : J) :
    K.tube i (1,0) = tip a F i 0 := by
  have hz : ‖(0:P)‖ ≤ r := by simpa using h.feet.positive.le
  rw [tip,body,h.rooms.left,h.feet.start i _ hz,← h.start_stop i]
  exact h.initial.base i 0 (hz.trans (h.feet.rim i).1.le)

theorem Setup.end_tip (h : Setup u f K g N F Q a r) (i : J) :
    N.tube i (1,0) = tip a F i 1 := by
  have hz : ‖(0:P)‖ ≤ r := by simpa using h.feet.positive.le
  rw [tip,body,h.rooms.right,h.feet.finish i _ hz]
  exact (congrArg (fun q => N.tube i (q,0)) (h.end_stop i).symm).trans
    (h.terminal.base i 0 (hz.trans (h.feet.rim i).2.le))

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Setup.clear
