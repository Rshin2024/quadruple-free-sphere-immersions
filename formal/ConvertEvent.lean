import ConvertEquality

/-!
# Realizing a physical crossing as a placement

At the outgoing time the sphere map is expressed in the same ambient
coordinates as the four terminal tubes. The placement represents the
incoming class after arbitrary further thinning. The centre follows the
chosen octant on a positive-time interval, in the original target.
-/

noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (World Levels)
open scoped ContDiff Topology Manifold
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (Kit Valid Sized Fits Represents)

def physical {χ ψ : World → Y} (h : Crossing.Ambient χ ψ) (y : Y) (s : ℝ) :
    WallSwitch.Ambient where
  toWorld X := y + ψ (s,X)
  toLocal X := χ (s,X-y)
  smooth := contDiff_const.add (h.inv_smooth.comp (f := fun X => (s,X))
    (contDiff_const.prodMk contDiff_id))
  inverse_smooth := h.smooth.comp (f := fun X => (s,X-y))
    (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  left X := by
    change χ (s,y + ψ (s,X) - y) = X
    rw [add_sub_cancel_left,h.right]
  right X := by
    change y + ψ (s,χ (s,X-y)) = X
    rw [h.left,add_sub_cancel]

variable {u : U} {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} (M : EventModel F t y p A ε)

def outgoing (L : ℝ) : WallSwitch.Ambient := physical M.ambient y (window L)
def site (L s : ℝ) := y + M.ψ (s,pole L)

theorem outgoing_old (L : ℝ) :
    (outgoing M L).toWorld ∘ M.movie L 2 = F (t + window L) := by
  funext x
  have hh := restore_old M 2 L x
  rw [restore,right_clock] at hh
  exact hh

theorem outgoing_new (L η : ℝ) :
    (outgoing M L).toWorld ∘ insertAt (M.movie L) (M.coding L) L η M.a =
      endpoint M L η := rfl

/-- The chart label and actual foot on the original sphere remain
available after the conversion. -/
structure Realization (u : U) (L : ℝ) (α : Placement) : Prop where
  positive : 0 < L
  feet : Feet (M.coding L) L α
  valid : Valid u (F (t+window L)) (kit (outgoing M L) M.a L α)
  sized : Sized u (F (t+window L)) (kit (outgoing M L) M.a L α) (join L) L
  fits : Fits (kit (outgoing M L) M.a L α) (join L)
  center : (kit (outgoing M L) M.a L α).center = site M L (window L)
  apply : ∀ η, widthOK L η →
    (kit (outgoing M L) M.a L α).apply (F (t+window L)) (join L) L η = endpoint M L η

theorem realization (h : Regular F) (hu : IsOpen u) (hy : y ∈ u) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ α : Placement, Realization M u L α := by
  filter_upwards [M.covered,restore_window M hu hy] with L hc hv
  have hin : Inside u (outgoing M L) L := by
    intro X hx
    have hh := hv 2 X hx
    rw [right_clock] at hh
    exact hh
  obtain ⟨α,hα,hv',hs,hfit,he⟩ := convert hc ((shorter h M L).2 2) hin
  have h₂ : (outgoing M L).toWorld ∘ M.movie L 2 = F (t + window L) := outgoing_old M L
  change Valid u ((outgoing M L).toWorld ∘ M.movie L 2) (kit _ M.a L α) at hv'
  change Sized u ((outgoing M L).toWorld ∘ M.movie L 2) (kit _ M.a L α) (join L) L at hs
  rw [h₂] at hv' hs
  refine ⟨α,hc.positive,hα,hv',hs,hfit,kit_center _ _ _ _,?_⟩
  intro η hη
  rw [← h₂,← outgoing_new M]
  exact he η hη

theorem site_smooth (L : ℝ) : ContDiff ℝ ∞ (site M L) :=
  contDiff_const.add (M.ambient.inv_smooth.comp (f := fun s => (s,pole L))
    (contDiff_id.prodMk contDiff_const))

theorem site_access (hu : IsOpen u) (hy : y ∈ u) :
    ∃ R > (0 : ℝ), ∀ᶠ L in 𝓝[>] (0 : ℝ), window L < R ∧
      ∀ s ∈ Icc (window L) R, site M L s ∈ u ∧ site M L s ∉ range (F (t+s)) ∧
        M.InteriorPoint (s,M.ψ (s,pole L)) := by
  have hW : {Z : Y | y+Z ∈ u} ∈ 𝓝 0 :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (show y+0 ∈ u by simpa))
  obtain ⟨R,hR,h⟩ := M.diagonal_tube hW
  have ht : Tendsto window (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous window := (continuous_const.mul continuous_id).mul continuous_const
    simpa [window] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hR)] with L hL hlt
  change 0 < L at hL
  refine ⟨hlt,fun s hs => ?_⟩
  have hs' : s ∈ Icc (Real.sqrt 3 * (20*L)) R := by
    rw [mul_comm (Real.sqrt 3)]
    exact hs
  obtain ⟨hw,hp⟩ := h (20*L) L hL (by linarith) s hs' (pole L)
    (by rw [sub_self]; simp [normSq]; positivity)
  refine ⟨hw,?_,hp⟩
  rintro ⟨x,hx⟩
  apply hp.1 x
  change F (t+s) x - y = _
  rw [hx,site,add_sub_cancel_left]


theorem widths {L : ℝ} (hL : 0 < L) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), widthOK L η := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < L/1000000))] with η hη he
  exact ⟨hη,he.le⟩

theorem crossing_kit (h : Regular F) (ho : Ordinary F t y p A)
    (hu : IsOpen u) (hf : ∀ s x, F s x ∈ u) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ α : Placement, Realization M u L α ∧
      Good u (F (t+window L)) ∧ ∀ c : Classes u, At u (F (t-window L)) c →
        Represents u (F (t+window L)) (kit (outgoing M L) M.a L α) (join L) c := by
  have hy : y ∈ u := ho.value 0 ▸ hf t (p 0)
  have ht : Tendsto window (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous window := (continuous_const.mul continuous_id).mul continuous_const
    simpa [window] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [realization M h hu hy,detour_properties h M hu hy hf,
    ht.eventually (ho.at_other_times h)] with L hm hd hfree
  obtain ⟨α,hα⟩ := hm
  have hL := hα.positive
  have hh : Good u (F (t+window L)) := by
    refine ⟨h.2 _,?_,hf _⟩
    exact hfree (by unfold window; positivity)
  refine ⟨α,hα,hh,fun c hc => hα.sized.identify hα.valid hh hu ?_⟩
  filter_upwards [widths hL] with η hη
  rw [hα.apply _ hη]
  obtain ⟨ha,h₀,h₁,_⟩ := hd hL η hη
  exact hc.transport (by rw [← h₀,← h₁]; exact Joined.of_times ha _ _)

end SphereQ.Convert
end
#print axioms SphereQ.Convert.site_access
#print axioms SphereQ.Convert.crossing_kit
