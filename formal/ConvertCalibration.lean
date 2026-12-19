import ConvertCalibrationChart

/-!
# The four physical signs of an ordinary event

The normal used in each sign test is computed at the original event.
The measured signs agree uniformly over all realizations of the
outgoing placement for sufficiently small scales. Only the retained
indices may be permuted.
-/
noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (World Levels)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (polar Side Signed)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
    {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} (M : EventModel F t y p A ε)
    {u : U} {L : ℝ} {α : Placement}

theorem Calibrating.signed (h : Calibrating M L) (hf : Regular F)
    (hr : Realization M u L α) (i : J) :
    Signed (F (t+window L)) (kit (outgoing M L) M.a L α) i (eventBits M i) := by
  let K := kit (outgoing M L) M.a L α
  let X := old M.a L i 0
  let g := F (t+window L)
  let φ := eventLevel M (M.q i) (window L)
  have hL := hr.positive
  have hg : Imm g := hf.2 _
  have h₀ : ‖(0:P)‖ < L := by simpa using hL
  have hb : normSq X ≤ (60*L)^2 := old_bound M.signs_ok hL i (by linarith)
  have he : g (K.foot i 0) = (outgoing M L).toWorld X := hr.base M i _ h₀.le
  have hx : K.foot i 0 ∈ M.U i := by
    have hu := (h.covered.code_iff.mp (hr.feet.code i 0 h₀.le)).2.1
    rw [label_mark] at hu
    exact hu
  obtain ⟨r,he',hs⟩ := h.lift X hb _ _ hx he
  have hside : Side g (K.foot i) 0 (-(eventRay M (M.q i))) (eventBits M i) :=
    (Attachments.side_invariant hg (hr.valid.smooth_foot i) (param_smooth _)
      (hr.valid.polar_ne hg i) (Attachments.polar_ne (param_smooth _)
        (Attachments.param_rank outward_regular _ _)) he').mpr hs
  have hz : ∀ᶠ q in 𝓝 (0:P), φ (g (K.foot i q)) = 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_mem (gt_mem_nhds h₀)] with q hq
    have hq' : ‖q‖ ≤ L := (show ‖q‖ < L from hq).le
    have hX := old_bound M.signs_ok hL i (hq'.trans (by linarith : L ≤ 3*L))
    rw [show g (K.foot i q) = _ from hr.base M i q hq']
    exact (h.levels _ hX i).eq_zero.mp (exterior_old M.signs_ok L i q)
  have ht := h.rays X hb i
  rw [← he] at ht
  exact signed_by_ray hr.valid hg ht.1 hz (h.incoming M α i) ht.2 hside

theorem calibrated (hf : Regular F) (ho : Ordinary F t y p A) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ {u α}, Realization M u L α →
      (kit (outgoing M L) M.a L α).bits (F (t+window L)) = eventBits M := by
  filter_upwards [calibrating M hf ho] with L h
  intro u α hr
  exact funext fun i => (h.signed M hf hr i).eq

theorem event_first (j : Fin 3) :
    eventBits M j.castSucc = true ↔
      ε (M.p j) * A (0,eventNormal F t (p (M.p j).castSucc)) (M.p j).castSucc *
        polar (param (p (M.p j).castSucc)) 0 < 0 := by
  rw [eventBits_iff,calibration,M.order.first,split_first]

theorem event_last : eventBits M 3 = true ↔
    M.σ * A (0,eventNormal F t (p 3)) 3 * polar (param (p 3)) 0 < 0 := by
  rw [eventBits_iff,calibration,M.order.last,split_last]

/-- The fourth weight comes from the original inverse conormal
axis and is independent of the choice of defining functions. -/
theorem event_sigma_axis {v : World} (hv : A v = Pi.single 3 1) :
    M.σ = Crossing.polarity v.1 := by
  have h := M.inverse.derivative v
  rw [M.derivative,hv] at h
  rw [Crossing.Model.σ,Crossing.side,Crossing.coefficient,
    Crossing.physical_derivative M.inverse,h]

theorem event_sigma_unique {ε' : Fin 3 → ℝ} (N : EventModel F t y p A ε') :
    M.σ = N.σ := by
  let v := fderiv ℝ M.H 0 (Pi.single 3 1)
  have hv : A v = Pi.single 3 1 := by
    rw [← M.derivative]
    exact M.inverse.symm.derivative _
  rw [event_sigma_axis M hv,event_sigma_axis N hv]

end SphereQ.Convert
end
#print axioms SphereQ.Convert.event_sigma_unique
#print axioms SphereQ.Convert.calibrated
#print axioms SphereQ.Convert.event_first
#print axioms SphereQ.Convert.event_last
