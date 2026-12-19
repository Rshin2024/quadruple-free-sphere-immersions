import MorinSymmetry

/-!
# Localizing the symmetric event

Only immersion at time zero is needed in the algebraic calculation.
Compactness and openness of the immersion condition supply the working
interval. Within it, the two nonsingular slices are reciprocal.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


open ChartMovie.Crossing (World Levels)

theorem local_regular :
    ∃ G : Movie, Regular G ∧ Ordinary G 0 common four levels ∧ G =ᶠ[𝓝 0] chart := by
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), Imm (chart s) :=
    (firstOrder_of_continuous (slices_continuous smooth)).imm (t:=0) imm_zero
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  let β : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := fun s => β s * s
  have hφ : ContDiff ℝ ∞ φ := β.contDiff.mul contDiff_id
  have hs (s : ℝ) : Imm (chart (φ s)) := by
    rcases le_or_gt r (dist s 0) with h₁|h₁
    · simpa [φ,β.zero_of_le_dist h₁] using imm_zero
    apply h
    rw [Real.dist_eq,sub_zero]
    rw [Real.dist_eq,sub_zero] at h₁
    unfold φ
    rw [abs_mul,abs_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans_lt h₁
  have he : (fun t => chart (φ t)) =ᶠ[𝓝 0] chart := by
    filter_upwards [ball_mem_nhds (0:ℝ) β.rIn_pos] with t ht
    simp [φ,β.one_of_mem_closedBall (ball_subset_closedBall ht)]
  exact ⟨_,⟨smooth.retime hφ,hs⟩,crossing.congr_germ he,he⟩

theorem interval :
    ∃ G : Movie, ∃ r ∈ Ioo (0:ℝ) (1/4), Regular G ∧ Ordinary G 0 common four levels ∧
      (∀ s ∈ Icc (-r) r, s ≠ 0 → Free (G s)) ∧ G r = mirror (G (-r)) ∧
      G (-r) = mirror (G r) := by
  obtain ⟨G,hg,ho,he⟩ := local_regular
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (he.and (ho.isolated hg))
  let r := min δ (1/4) / 2
  have h : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  have hr : r ∈ Ioo (0:ℝ) (1/4) :=
    ⟨half_pos h,(half_lt_self h).trans_le (min_le_right _ _)⟩
  have hs {s : ℝ} (h₁ : s ∈ Icc (-r) r) : dist s 0 < δ := by
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr h₁).trans_lt ((half_lt_self h).trans_le (min_le_left _ _))
  have h₀ : -r ≤ r := by linarith [hr.1]
  have h1 := (hh (hs (left_mem_Icc.mpr h₀))).1
  have h2 := (hh (hs (right_mem_Icc.mpr h₀))).1
  exact ⟨G,r,hr,hg,ho,fun _ h₁ => (hh (hs h₁)).2,
    by rw [h1,h2,mirror_time,neg_neg],by rw [h1,h2,mirror_time]⟩

theorem reciprocal {G : Movie} {r : ℝ} (hc : Cancellation)
    (hr : 0 < r) (hg : Regular G) (ho : Ordinary G 0 common four levels)
    (he : ∀ s ∈ Icc (-r) r, s ≠ 0 → Free (G s))
    {x y : C} (hx : At univ (G (-r)) x) (hy : At univ (G r) y) :
    Reciprocal univ x y := by
  have hh : times G (-r) r = {0} := by
    ext s
    constructor
    · intro h
      exact (show s = 0 from Classical.byContradiction fun hs => h.2 (he s h.1 hs))
    · rintro (rfl : s = 0)
      exact ⟨⟨by linarith,hr.le⟩,ho.singular⟩
  have ht : TransverseOn G (-r) r := by
    intro s hs
    rw [hh,mem_singleton_iff] at hs
    exact hs.symm ▸ ⟨_,_,_,ho⟩
  have h := placement_chain hg isOpen_univ (fun _ _ => mem_univ _) (by linarith) ht hx hy
  rw [hh,ncard_singleton] at h
  exact ((h.reduce hc).resolve_left (fun h => (by decide : ¬1%2=0) h.1)).2

end SphereQ.Morin
end
