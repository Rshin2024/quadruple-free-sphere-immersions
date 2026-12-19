import FootPathUniform

/-!
# Joining two ordered quadruples of source disks

A single positive radius works for the whole time interval. The
endpoint disks agree with the prescribed parametrizations, including
their nonlinear terms. They are embedded, mutually disjoint and
regular for any underlying immersion. The path is jointly smooth
on all of real time and the entire parameter plane.
-/

noncomputable section
namespace SphereQ.Attachments
open Set Filter Function Topology Metric
open Tubes (J Feet)
open scoped ContDiff Manifold

structure FootPath (K N : Kit) (a : Feet) (r : ℝ) : Prop where
  positive : 0 < r
  rim : ∀ i, r < K.rim i ∧ r < N.rim i
  smooth : ∀ i, ContMDiff 𝓘(ℝ,ℝ × P) (𝓡 2) ∞ (uncurry (a i))
  start : ∀ i p, ‖p‖ ≤ r → a i 0 p = K.foot i p
  finish : ∀ i p, ‖p‖ ≤ r → a i 1 p = N.foot i p
  before : ∀ i t, t ≤ 0 → a i t = a i 0
  after : ∀ i t, 1 ≤ t → a i t = a i 1
  rank : ∀ t ∈ I, ∀ i p, ‖p‖ ≤ r → Injective (fderiv ℝ (outward ∘ a i t) p)
  disjoint : ∀ t ∈ I, ∀ i p j q, ‖p‖ ≤ r → ‖q‖ ≤ r → a i t p = a j t q → i = j ∧ p = q

variable {u v : U} {f g : Map} {K N : Kit} {a : Feet} {r t : ℝ} {p : P}

theorem FootPath.slice (h : FootPath K N a r) (i : J) (t : ℝ) :
    ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (a i t) :=
  (h.smooth i).comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id).contMDiff

theorem FootPath.regular (h : FootPath K N a r) (hf : Imm f)
    (ht : t ∈ I) (i : J) (hp : ‖p‖ ≤ r) : Injective (fderiv ℝ (f ∘ a i t) p) :=
  transfer_rank (h.slice i t) outward_regular hf (h.rank t ht i p hp)

theorem FootPath.germ (h : FootPath K N a r) (ht : t ∈ I) (i : J)
    (hp : ‖p‖ ≤ r) : Tubes.FootGerm a i t p :=
  moving_germ (h.smooth i) outward_regular (h.rank t ht i p hp)

theorem FootPath.embedded (h : FootPath K N a r) (ht : t ∈ I) (i : J) :
    IsClosedEmbedding ((closedBall (0:P) r).domRestrict (a i t)) := by
  have : CompactSpace ↥(closedBall (0:P) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply Continuous.isClosedEmbedding ((h.slice i t).continuous.comp continuous_subtype_val)
  intro p q he
  exact Subtype.ext (h.disjoint t ht i p i q (mem_closedBall_zero_iff.mp p.property)
    (mem_closedBall_zero_iff.mp q.property) he).2

theorem FootPath.orientation (h : FootPath K N a r) (ht : t ∈ I) (i : J) :
    0 < polar (K.foot i) 0 * polar (a i t) 0 := by
  have hne (s) (hs : s ∈ I) : polar (a i s) 0 ≠ 0 :=
    polar_ne (h.slice i s) (h.rank s hs i 0 (by rw [norm_zero]; exact h.positive.le))
  have h0 : polar (a i 0) 0 = polar (K.foot i) 0 := by
    have he : a i 0 =ᶠ[𝓝 (0:P)] K.foot i := by
      filter_upwards [closedBall_mem_nhds (0:P) h.positive] with p hp
      exact h.start i p (mem_closedBall_zero_iff.mp hp)
    unfold polar
    rw [he.eq_of_nhds,(he.fun_comp outward).fderiv_eq]
  let F := fun s p => outward (a i s p)
  have hs : ContDiff ℝ ∞ (uncurry F) := (outward_regular.1.comp (h.smooth i)).contDiff
  have hc : Continuous (fun s => polar (a i s) 0) := by
    have hd : Continuous (fun s => fderiv ℝ (F s) 0) := by
      simp_rw [FeetPath.spatial_derivative hs]
      exact ((hs.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const
    have hv : Continuous (fun s => F s 0) := hs.continuous.comp (continuous_id.prodMk continuous_const)
    exact continuous_det hv (hd.clm_apply continuous_const) (hd.clm_apply continuous_const)
  rw [← h0]
  have hinit := hne 0 ⟨le_rfl,zero_le_one⟩
  by_contra! hn
  have hc' : Continuous (fun s => polar (a i 0) 0 * polar (a i s) 0) := continuous_const.mul hc
  have hp : 0 < polar (a i 0) 0 * polar (a i 0) 0 := mul_self_pos.mpr hinit
  obtain ⟨s,hmem,he⟩ := intermediate_value_Icc' ht.1 hc'.continuousOn ⟨hn,hp.le⟩
  exact (mul_ne_zero hinit (hne s ⟨hmem.1,hmem.2.trans ht.2⟩)) he

/-- The supplied polar condition is sufficient even for feet on two
different old immersed surfaces. -/
theorem foot_path (hK : Valid u f K) (hN : Valid v g N)
    (ho : ∀ i, 0 < polar (K.foot i) 0 * polar (N.foot i) 0) :
    ∃ (a : Feet) (r : ℝ), FootPath K N a r := by
  obtain ⟨c,hc,hd⟩ := FeetPath.common_chart K.foot N.foot
  choose F hF using fun i => FeetPath.prepare (hK.smooth_foot i) (hc i)
  choose G hG using fun i => FeetPath.prepare (hN.smooth_foot i) (hd i)
  obtain ⟨H,hH,h₀,h₁⟩ := FeetPath.make_motion (fun i => (hF i).smooth)
    (fun i => (hG i).smooth) (FeetPath.distinct_centers hK hF)
    (FeetPath.distinct_centers hN hG) (fun i => FeetPath.same_jac (hF i) (hG i) (ho i))
  obtain ⟨δ,hδ,hr,hi⟩ := hH.uniform
  have he : ∀ᶠ p in 𝓝 (0:P), ∀ i,
      K.foot i p = param c (F i p) ∧ N.foot i p = param c (G i p) ∧
      ‖p‖ < K.rim i ∧ ‖p‖ < N.rim i := by
    refine eventually_all.mpr fun i => ?_
    exact (hF i).agrees.and ((hG i).agrees.and
      ((continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0:P)‖ < K.rim i by rw [norm_zero]; exact hK.rim_pos i)).and
       (continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0:P)‖ < N.rim i by rw [norm_zero]; exact hN.rim_pos i))))
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp he
  let r := min ε δ / 2
  have hp : 0 < r := by unfold r; positivity
  obtain ⟨hrε,hrδ⟩ := lt_min_iff.mp (show r < min ε δ from half_lt_self (by positivity))
  have hend (p : P) (hm : ‖p‖ ≤ r) := hε' (y := p)
    (by rw [dist_zero_right]; exact hm.trans_lt hrε)
  let a : Feet := fun i t p => param c (H i t p)
  refine ⟨a,r,hp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have he' : ‖r • Mount.e₁‖ = r := by
      have h : ‖Mount.e₁‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        simp [MarkedDisks.plane_norm,Mount.e₁]
      rw [norm_smul_of_nonneg hp.le,h,mul_one]
    simpa only [he'] using (hend _ he'.le i).2.2
  · exact fun i => (param_smooth c).comp (hH.smooth i).contMDiff
  · intro i p hm
    rw [show a i 0 p = param c (H i 0 p) from rfl,h₀ i 0 le_rfl]
    exact (hend p hm i).1.symm
  · intro i p hm
    rw [show a i 1 p = param c (H i 1 p) from rfl,h₁ i 1 le_rfl]
    exact (hend p hm i).2.1.symm
  · intro i t ht
    funext p; simp only [a,h₀ i t ht,h₀ i 0 le_rfl]
  · intro i t ht
    funext p; simp only [a,h₁ i t ht,h₁ i 1 le_rfl]
  · intro t ht i p hm
    have hs : ContDiff ℝ ∞ (H i t) :=
      (hH.smooth i).comp (f := Prod.mk t) (contDiff_const.prodMk contDiff_id)
    exact rank_comp_at hs.contDiffAt
      ((outward_regular.1.comp (param_smooth c)).contDiff.contDiffAt)
      (hr t ht i p (hm.trans hrδ.le)) (param_rank outward_regular c _)
  · intro t ht i p j q h1 h2 h
    exact hi t ht i p j q (h1.trans hrδ.le) (h2.trans hrδ.le) (FeetPath.param_injective c h)

theorem FootPath.necessary (h : FootPath K N a r) (i : J) :
    0 < polar (K.foot i) 0 * polar (N.foot i) 0 := by
  have he : a i 1 =ᶠ[𝓝 (0:P)] N.foot i := by
    filter_upwards [closedBall_mem_nhds (0:P) h.positive] with p hp
    exact h.finish i p (mem_closedBall_zero_iff.mp hp)
  have hp := h.orientation (t := 1) ⟨zero_le_one,le_rfl⟩ i
  unfold polar at hp ⊢
  rwa [he.eq_of_nhds,(he.fun_comp outward).fderiv_eq] at hp

theorem foot_path_iff (hK : Valid u f K) (hN : Valid v g N) :
    (∃ (a : Feet) (r : ℝ), FootPath K N a r) ↔
      ∀ i, 0 < polar (K.foot i) 0 * polar (N.foot i) 0 :=
  ⟨fun ⟨_,_,h⟩ => h.necessary,foot_path hK hN⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.foot_path_iff
#print axioms SphereQ.Attachments.foot_path
#print axioms SphereQ.Attachments.FootPath.orientation
#print axioms SphereQ.Attachments.FootPath.embedded
#print axioms SphereQ.Attachments.FootPath.germ
