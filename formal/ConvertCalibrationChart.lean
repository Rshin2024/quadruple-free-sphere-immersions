import ConvertCalibrationLevel

/-!
# Uniform calibration in the outgoing chart

The retained axes use their prescribed octant signs and the moving
sheet uses the sign of its level on the later triple. On that sheet
the positive model coordinate is time minus height.
-/
noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (World Levels Patch IsSign SameSide Covered)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (polar pressure Side)

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
    {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} (M : EventModel F t y p A ε)

theorem side_scale {a b s : ℝ} (hs : IsSign s) (h : SameSide (s*a) b) :
    SameSide a (s*b) := by
  have h' := h.scale s
  rwa [← mul_assoc,hs.sq,one_mul] at h'

theorem exterior_level (L : ℝ) (X : Y)
    (h : Crossing.Equations (fun w => M.G w ∘ M.q) M.χ (ε ∘ M.p)
      M.a M.σ (window L,M.ψ (window L,X))) (i : J) :
    SameSide (exterior M.a L i X)
      (eventLevel M (M.q i) (window L) ((outgoing M L).toWorld X)) := by
  have he : (outgoing M L).toWorld X = y + M.ψ (window L,X) := rfl
  rw [he,eventLevel,add_sub_cancel_left]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change SameSide (exterior M.a L 3 X) (splitFour ε M.σ (M.q 3) * M.G _ (M.q 3))
    rw [exterior,split_last,M.order.last,split_last]
    have hh := h.2
    simp only [M.ambient.right,comp_apply,M.order.last] at hh
    exact side_scale M.fourth_sign hh
  · rw [exterior,split_first,M.order.first,split_first]
    have hh := h.1 j
    simp only [M.ambient.right,comp_apply,M.order.first] at hh
    exact side_scale (M.octant _) hh

structure Calibrating (L : ℝ) : Prop where
  covered : Covered (M.movie L) M.U M.a L
  levels : ∀ X, normSq X ≤ (60*L)^2 → ∀ i,
    SameSide (exterior M.a L i X)
      (eventLevel M (M.q i) (window L) ((outgoing M L).toWorld X))
  rays : ∀ X, normSq X ≤ (60*L)^2 → ∀ i,
    DifferentiableAt ℝ (eventLevel M (M.q i) (window L)) ((outgoing M L).toWorld X) ∧
      0 < fderiv ℝ (eventLevel M (M.q i) (window L))
        ((outgoing M L).toWorld X) (eventRay M (M.q i))
  lift : ∀ X, normSq X ≤ (60*L)^2 → ∀ i, ∀ x ∈ M.U i,
    F (t+window L) x = (outgoing M L).toWorld X →
      ∃ r, x = param (p (M.q i)) r ∧
        Side (F (t+window L)) (param (p (M.q i))) r (-(eventRay M (M.q i))) (eventBits M i)

theorem calibrating (hf : Regular F) (ho : Ordinary F t y p A) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), Calibrating M L := by
  have hz : Crossing.liftSpace M.ψ 0 = 0 := by
    have he := M.ambient.left 0 0
    rw [Prod.mk_zero_zero,M.normal.zero] at he
    exact Prod.ext rfl he
  have ht : Tendsto (Crossing.liftSpace M.ψ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (Crossing.liftSpace M.ψ) :=
      continuous_fst.prodMk M.ambient.inv_smooth.continuous
    simpa only [hz] using hc.tendsto 0
  have h := ht.eventually (M.normal.planes.and ((eventually_all.mpr
    (level_positive M hf ho)).and (eventually_all.mpr (lift_side M hf ho))))
  filter_upwards [M.covered,Crossing.cylinder h] with L hL hW
  have hw := hW 2
  rw [right_clock] at hw
  refine ⟨hL,fun X hX i => exterior_level M L X (hw X hX).1 i,
    fun X hX i => (hw X hX).2.1 (M.q i),?_⟩
  intro X hX i x hx he
  apply (hw X hX).2.2 i x hx
  change F (t+window L) x - y = M.ψ (window L,X)
  rw [he]
  exact add_sub_cancel_left _ _

variable {u : U} {L : ℝ} {α : Placement}

theorem Realization.base (h : Realization M u L α) (i : J) (r : P) (hr : ‖r‖ ≤ L) :
    F (t+window L) (α i r) = (outgoing M L).toWorld (old M.a L i r) :=
  (h.valid.base i r hr).symm.trans
    (congrArg (outgoing M L).toWorld (solid_base M.signs_ok h.positive i r))

theorem Calibrating.incoming (h : Calibrating M L) (α : Placement) (i : J) :
    let K := kit (outgoing M L) M.a L α
    ∀ᶠ s in 𝓝[<] (K.stop i), 0 < eventLevel M (M.q i) (window L) (K.tube i (s,0)) := by
  have hL := h.covered.positive
  have hstop := hL.trans_le (stop_long hL i)
  change ∀ᶠ s in 𝓝[<] (stop L i),
    0 < eventLevel M (M.q i) (window L) ((outgoing M L).toWorld (core M.a L i s))
  filter_upwards [exterior_near_stop M.signs_ok hL i,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hstop)] with s hs hq hp
  have hm := core_bounds M.signs_ok hL i (show s ∈ Ioc (0:ℝ) (stop L i) from
    ⟨hp,(show s < stop L i from hq).le⟩)
  exact (h.levels _ (hm.2.trans (by nlinarith [sq_nonneg L])) i).pos.mp hs

end SphereQ.Convert
end
#print axioms SphereQ.Convert.calibrating
#print axioms SphereQ.Convert.Calibrating.incoming
