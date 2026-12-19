import FingerFixed

/-!
# Extraction in a selected octant with the exterior fixed

Use a spacetime shear if the original direction gives dependent
spatial conormals. The old exterior remains fixed at every time.
The comparison chart is then pulled back to the original target.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Represents)
open SphereQ.Convert (Realization site outgoing kit)

variable {u : U} {f g : SphereQ.Map} {F : Movie} {t R : ℝ} {y : Y}
  {p : Fin 4 → S} {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {C : Set S}

structure Once (u : U) (F : Movie) (t : ℝ) (y : Y) (p : Fin 4 → S)
    (A : World →L[ℝ] Levels) (C : Set S) (R : ℝ) : Prop where
  regular : SphereQ.Regular F
  inside : ∀ s x, F s x ∈ u
  event : Ordinary F t y p A
  time : t ∈ Ioo (0:ℝ) 1
  sole : times F 0 1 = {t}
  positive : 0 < R
  fixed : ∀ s x, x ∈ C → F s x = F 0 x
  outside : ∀ s x, x ∈ C → F s x ∉ smallBall y R

theorem Once.free (h : Once u F t y p A C R) {s : ℝ} (hs : s ∈ I) (hn : s ≠ t) :
    Free (F s) := by
  by_contra hq
  have hi : s ∈ times F 0 1 := ⟨hs,hq⟩
  rw [h.sole] at hi
  exact hn hi

theorem Once.extract (h : Once u F t y p A C R) (hu : IsOpen u)
    (M : EventModel F t y p A ε) {x : Classes u} (hx : At u (F 0) x) :
    ∃ δ > (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ α,
      Realization M u L α ∧ Joined u (F (t+window L)) (F 1) ∧
      Represents u (F (t+window L)) (kit (outgoing M L) M.a L α) (Convert.join L) x ∧
      (∀ s ∈ Icc (window L) δ, site M L s ∈ u ∧ site M L s ∉ range (F (t+s)) ∧
        M.InteriorPoint (s,M.ψ (s,pole L))) ∧ window L < δ ∧
      ∀ η, widthOK L η → FixedJoin u C (F 0)
        ((kit (outgoing M L) M.a L α).apply (F (t+window L)) (Convert.join L) L η) := by
  have hy : y ∈ u := (h.event.value 0) ▸ h.inside t (p 0)
  obtain ⟨δ,hδ,ha⟩ := Convert.site_access M hu hy
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h.event.window h.regular h.time.1 h.time.2,
    Convert.crossing_kit M h.regular h.event hu h.inside,ha,
    detour_properties h.regular M hu hy h.inside,
    restore_window M (small_open y R) (in_small h.positive y)] with L hL hK hc hd hs
  obtain ⟨α,hh,_,hrep⟩ := hK
  have h₀ : FixedJoin u C (F 0) (F (t-window L)) := by
    apply FixedJoin.interval h.regular h.inside hL.2.1.le _ h.fixed
    intro s hb
    exact h.free ⟨hb.1,by linarith [hb.2,hL.1,h.time.2]⟩ (by linarith [hb.2,hL.1])
  have h₁ : Joined u (F (t+window L)) (F 1) := by
    apply h.regular.free_interval h.inside hL.2.2.1.le
    intro s hb
    exact h.free ⟨by linarith [hb.1,hL.1,h.time.1],hb.2⟩ (by linarith [hb.1,hL.1])
  refine ⟨α,hh,h₁,hrep x (hx.transport h₀.joined),hc.2,hc.1,fun η hη => ?_⟩
  rw [hh.apply η hη]
  obtain ⟨hp,hp₀,hp₁,he⟩ := hd hh.positive η hη
  apply h₀.trans
  apply FixedJoin.between hp hp₀ hp₁
  intro s z hz
  have hi : (21*L)^2 < normSq (M.movie L s z) := by
    by_contra! hn
    have hb := hs s (M.movie L s z) (hn.trans (by nlinarith [sq_nonneg L]))
    have hm : restore M L (M.movie L) s z ∈ smallBall y R := hb
    rw [restore_old] at hm
    exact h.outside _ z hz hm
  exact (he s z hi).trans ((h.fixed _ _ hz).trans (h.fixed _ _ hz).symm)

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Once.extract
