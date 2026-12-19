import PlacementInverse

/-! # A protected radius for the whole time interval -/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Placement TubesAt Width FootGerm)
open Sleeves (Straight Euclidean Port)

variable {u : U} {F : Movie} {K : ℝ → Kit} {d R : Width} {r L t : ℝ}

theorem room_pos {C : WallSwitch.Ambient} {X : Y} (hn : X ≠ C.toWorld 0) :
    0 < normSq (C.toLocal X) := by
  by_contra! h
  have hz := norm_of_normSq (X:=C.toLocal X) (le_refl (0:ℝ)) (by simpa using h)
  exact hn ((C.right X).symm.trans (congrArg _ (norm_le_zero_iff.mp hz)))

theorem uniform_clearance {Z : Type*} [TopologicalSpace Z] {B : Set Z}
    (hc : IsCompact B) {v : Z → Y} (hv : Continuous v) (hn : ∀ z ∈ B, 0 < normSq (v z)) :
    ∀ᶠ L in 𝓝 (0:ℝ), ∀ z ∈ B, (L/12)^2 < normSq (v z) := by
  apply hc.eventually_forall_of_forall_eventually
  intro z hz
  have h₁ : Continuous (fun z : ℝ × Z => (z.1/12)^2) := by fun_prop
  have h₂ := ChartMovie.Pasting.ns_cont.comp (hv.comp (continuous_snd (X:=ℝ)))
  exact (isOpen_lt h₁ h₂).mem_nhds (show (0,z) ∈ _ from by
    change ((0:ℝ)/12)^2 < normSq (v z)
    simpa using hn z hz)

theorem Sweep.old (h : Sweep u F K d R) (hf : Regular F) :
    ∀ᶠ L in 𝓝 (0:ℝ), ∀ t ∈ I, ∀ x, (L/12)^2 < normSq ((K t).room.toLocal (F t x)) := by
  have hs : Continuous (fun z : ℝ × S => (K z.1).room.toLocal (F z.1 z.2)) :=
    h.local_map.continuous.comp (continuous_fst.prodMk hf.1.cont)
  have he := uniform_clearance (isCompact_Icc.prod (isCompact_univ (X:=S))) hs
    (fun z hz => room_pos ((h.valid z.1 hz.1).clear z.2))
  exact he.mono fun _ hl t ht x => hl (t,x) ⟨ht,mem_univ _⟩

theorem Sweep.reserved (h : Sweep u F K d R) (hu : IsOpen u) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ t ∈ I, ∀ X, normSq X ≤ (L/12)^2 → (K t).room.toWorld X ∈ u := by
  have hn : ∀ᶠ X in 𝓝 (0:Y), ∀ t ∈ I, (K t).room.toWorld X ∈ u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc := h.world.continuous.comp (f:=Prod.swap) (continuous_snd.prodMk continuous_fst)
    exact (hc.tendsto (0,t)).eventually_mem (hu.mem_nhds (h.valid t ht).center)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hn
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with L hL hl
  change 0 < L at hL
  intro t ht X hX
  have hb : ‖X‖ < δ := (norm_of_normSq (by positivity) hX).trans_lt (by linarith)
  exact hd (by rwa [dist_zero_right]) t ht

theorem Sweep.far (h : Sweep u F K d R) (hr : 0 < r) :
    ∀ᶠ L in 𝓝 (0:ℝ), ∀ t ∈ I, ∀ i q, q ∈ Icc r (d i) →
      (L/12)^2 < normSq ((K t).room.toLocal ((K t).tube i (q,0))) := by
  have hh : ∀ᶠ L in 𝓝 (0:ℝ), ∀ i : J, ∀ z ∈ I ×ˢ Icc r (d i),
      (L/12)^2 < normSq ((K z.1).room.toLocal ((K z.1).tube i (z.2,0))) := by
    apply eventually_all.mpr
    intro i
    have hs : Continuous (fun z : ℝ × ℝ =>
        (K z.1).room.toLocal ((K z.1).tube i (z.2,0))) :=
      h.local_map.continuous.comp (continuous_fst.prodMk
        ((h.smooth i).continuous.comp (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const))))
    apply uniform_clearance (isCompact_Icc.prod isCompact_Icc) hs
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have hq' : q ∈ Ioc 0 ((K t).stop i) := by
      rw [(h.common t ht).1]
      exact ⟨hr.trans_le hq.1,hq.2⟩
    exact room_pos ((h.valid t ht).away ⟨(i,q),hq'⟩)
  exact hh.mono fun _ hl t ht i q hq => hl i (t,q) ⟨ht,hq⟩

theorem Sweep.end_clear (h : Sweep u F K d R) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ t ∈ I, ∀ i q, q ∈ Icc (L/10) (d i) →
      (L/12)^2 < normSq ((K t).room.toLocal ((K t).tube i (q,0))) := by
  obtain ⟨r,hr,hc⟩ := h.collar
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (h.far hr)] with L hL hh
  change 0 < L at hL
  intro t ht i q hq
  rcases le_or_gt r q with h1|h1
  · exact hh t ht i q ⟨h1,hq.2⟩
  obtain ⟨T,hT,he⟩ := hc t ht i
  have hq0 : 0 ≤ q := by linarith [hq.1]
  rw [he _ (by change |q| ≤ r; rw [abs_of_nonneg hq0]; exact h1.le)
    (by simp [hr.le]),(K t).room.left,hT.length]
  simpa using (sq_lt_sq₀ (by positivity : 0 ≤ L/12) hq0).mpr (by linarith [hq.1])

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Sweep.end_clear
