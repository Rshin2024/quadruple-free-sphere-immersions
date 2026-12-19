import AxisSmooth

/-! # Existence of the unperturbed family for relative routing -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A : Curves} {v : Velocities} {i : J}

theorem Approach.ne (h : Approach F K N a v) (ht : t ∈ I) (i : J) : v i t ≠ 0 := by
  intro he
  have hh := h.rank t ht i
  rw [he] at hh
  apply one_ne_zero (α:=ℝ)
  have hm := hh (a₁:=((1,0):Section)) (a₂:=0) (by simp [Sleeves.columns_apply])
  exact congrArg Prod.fst hm

theorem Setup.seed (h : Setup u f K g N F Q a r) (hv : Approach F K N a v)
    (hu : IsOpen u) :
    ∃ b, Route.Seed u F (fill (direct a F Q v) K N) (Attachments.sites a) b (origin Q) ∧
      (∀ i t q, |q| ≤ b → fill (direct a F Q v) K N i t q = ray Q i t q) ∧
      ∀ i, Straight (Q 0) (direction i) b (K.tube i) ∧
        Straight (Q 1) (direction i) b (N.tube i) := by
  let A := fill (direct a F Q v) K N
  obtain ⟨s,hs,h₃,hst⟩ := h.pair
  obtain ⟨δ,hδ,hclear⟩ := h.clear hu
  let b := min (s/2) δ
  have hb : 0 < b := lt_min (half_pos hs) hδ
  have hl : b < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hd : b ≤ δ := min_le_right _ _
  have hg (i : J) (t : ℝ) {q : ℝ} (hq : |q| ≤ s) : A i t q = ray Q i t q :=
    fill_radial hs h₃ hst a F v i t hq
  have hm (i : J) (t : ℝ) {q : ℝ} (hq : q ∈ Icc 0 b) : A i t q = ray Q i t q :=
    hg i t (by rw [abs_of_nonneg hq.1];exact hq.2.trans hl.le)
  have hfixed (t : ℝ) (ht : Route.boundary t) :
      Route.Compatible F A t ∧ ∀ i q, q ∈ I →
        deriv (A i t) q ≠ 0 ∧ A i t q ∈ u ∧ (0 < q → A i t q ≠ origin Q t) := by
    obtain ⟨k,hk,hstop,he,ho⟩ := h.fill_station v ht
    rw [← ho]
    exact at_boundary (A:=A) hk hstop he
  refine ⟨b,?_,fun i t _ hq => hg i t (hq.trans hl.le),fun i =>
    ⟨straight_smaller (hst i).1 hl.le,straight_smaller (hst i).2 hl.le⟩⟩
  refine ⟨h.smooth_data hv,h.rooms.allowed,hu,hb,by linarith,h.origin_smooth,
    ?_,?_,fun _ ht => h.distinct ht,?_,?_,?_,?_,?_,fun t ht => (hfixed t ht).1,
    fun i t ht q hq => ((hfixed t ht).2 i q hq).1,
    fun i t ht q hq => ((hfixed t ht).2 i q (Ioc_subset_Icc_self hq)).2.2 hq.1,
    fun i t ht q hq => ((hfixed t ht).2 i q hq).2.1⟩
  · intro i t _
    exact (hm i t (q:=0) ⟨le_rfl,hb.le⟩).trans (by simp [ray,origin])
  · intro t ht i q hq x
    change F t x ≠ A i t q
    rw [hm i t hq]
    exact (hclear q ⟨hq.1,hq.2.trans hd⟩ i t ht).2 x
  · intro t _ w z hw hz he
    change A w.val.1 t w.val.2 = A z.val.1 t z.val.2 at he
    rw [hm _ t ⟨w.property.1.le,hw⟩,hm _ t ⟨z.property.1.le,hz⟩] at he
    exact ray_distinct Q t w z he
  · intro i t _ q hq
    have he : A i t =ᶠ[𝓝 q] ray Q i t := by
      have hq' : |q| < s := by rw [abs_of_nonneg hq.1];exact hq.2.trans_lt hl
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hq')] with z hz
      exact hg i t hz.le
    change deriv (A i t) q ≠ 0
    rw [he.deriv_eq]
    exact ray_speed _ _ _ _
  · intro i t ht
    rw [h.fill_deriv hv]
    exact hv.ne ht _
  · intro i t _ q hq
    change A i t q ≠ _
    rw [hm i t (Ioc_subset_Icc_self hq)]
    exact ray_misses _ _ _ hq.1
  · intro i t ht q hq
    change A i t q ∈ u
    rw [hm i t hq]
    exact (hclear q ⟨hq.1,hq.2.trans hd⟩ i t ht).1

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Setup.seed
