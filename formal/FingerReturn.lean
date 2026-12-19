import FingerCenter

/-!
# The chosen center returns to the original background

After the extraction, the center follows the positive diagonal in
the moving chart. On a later time slice choose the scale small enough
that it can remain fixed through the rest of the withdrawal.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Trace Represents Like Valid Fits Kit)
open SphereQ.Convert (Realization site outgoing kit)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f} {x : Classes u}
  {M : EventModel F t (K.tube 0) K.four A ε} {α : Tubes.Placement}

structure Returned (K : Data u f) (x : Classes u)
    (M : EventModel F t (K.tube 0) K.four A ε) (s L : ℝ) (α : Tubes.Placement) : Prop where
  realization : Realization M u L α
  represents : Represents u (F (t+window L)) (kit (outgoing M L) M.a L α) (Convert.join L) x
  fix : ∀ η, widthOK L η → FixedJoin u K.exterior K.bubble
    ((kit (outgoing M L) M.a L α).apply (F (t+window L)) (Convert.join L) L η)
  reach : site M L s ∈ u ∧ site M L s ∉ range f
  octant : M.InteriorPoint (s,M.ψ (s,pole L))
  transport : Trace u (F (t+window L)) (site M L (window L)) f (site M L s)

theorem returning (ho : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (h0 : F 0 = K.bubble) (h1 : FixedJoin u K.supportᶜ (F 1) f)
    (hf : ∀ s z, z ∉ K.support → F s z = f z)
    (hu : IsOpen u) (hx : At u K.bubble x) (M : EventModel F t (K.tube 0) K.four A ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), M.ψ (s,0) = 0 ∧
      ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ α, Returned K x M s L α := by
  obtain ⟨δ,hδ,h⟩ := ho.extract hu M (x:=x) (by rwa [h0])
  have ht : 0 < 1-t := sub_pos.mpr ho.time.2
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (centered M hf),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)] with s hs hψ hl hs'
  change 0 < s at hs
  have hb : t+s < 1 := by linarith
  have hm := K.transport_near (suffix ho hf h1 hs hb)
  have htend : Tendsto window (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous window := (continuous_const.mul continuous_id).mul continuous_const
    simpa [window] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ⟨hψ,?_⟩
  filter_upwards [h,(site_limit M hψ).eventually hm,htend.eventually (gt_mem_nhds hs)]
    with L hL hW hls
  obtain ⟨α,hα,_,hr,ha,_,hh⟩ := hL
  obtain ⟨h₁,h₂,h₃⟩ := ha s ⟨hls.le,hl.le⟩
  obtain ⟨h₄,h₅⟩ := hW h₂
  have H := follow_site ho M hα.positive hb.le hls.le
    (fun j hj => (ha j ⟨hj.1,hj.2.trans hl.le⟩).2.1)
  rw [h0] at hh
  exact ⟨α,hα,hr,hh,⟨h₁,h₄⟩,h₃,H.trans h₅⟩

theorem Data.returned (K : Data u f) (h : Round K) (hu : IsOpen u) (hx : At u K.bubble x) :
    ∃ (F : Movie) (t : ℝ) (A : World →L[ℝ] Levels),
      Once u F t (K.tube 0) K.four A K.exterior K.reserve ∧ F 0 = K.bubble ∧
      ∀ ε : Fin 3 → ℝ, signOK ε → ∃ M : EventModel F t (K.tube 0) K.four A ε,
      ∀ᶠ s in 𝓝[>] (0:ℝ), M.ψ (s,0) = 0 ∧
        ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ α, Returned K x M s L α := by
  obtain ⟨F,t,A,ho,h0,h1,hf⟩ := K.once h
  refine ⟨F,t,A,ho,h0,fun ε hε => ?_⟩
  obtain ⟨M⟩ := ho.event.model ho.regular hε
  exact ⟨M,returning ho h0 h1 hf hu hx M⟩

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.returned
