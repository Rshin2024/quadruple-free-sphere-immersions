import SleeveSplice

/-!
# Solid chart construction along a smooth moving family of axes

The end charts are preserved as functions everywhere. The prescribed
foot parametrizations are preserved on the given closed disks, and a
single positive straight collar is obtained for all times.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

variable {G : Solid} {Q : ℝ → Full} {β : ContDiffBump (0:Section)}

def restored (room : Room) (G : Solid) (Q : ℝ → Full) (β : ContDiffBump (0:Section)) :
    Solid := fun t z => (room t).toWorld (blended (pulled room G) Q β t z)

theorem restored_fixed {z : Section} (h : β.rOut ≤ ‖z‖) (room : Room)
    (G : Solid) (Q : ℝ → Full) (t : ℝ) : restored room G Q β t z = G t z := by
  rw [restored,blended_outside _ _ _ _ h,pulled,(room t).right]

theorem restored_end (h : Input A H B₀ B₁ room d b c)
    (hQ : PortPath d (initial (pulled room G)) Q) (hb : β.rOut ≤ b)
    (ht : t ∈ I) (he : G t = B) (hs : Straight (room t) d b B) :
    restored room G Q β t = B := by
  funext z
  rcases le_total β.rOut ‖z‖ with hz|hz
  · rw [restored_fixed hz,he]
  rw [restored,blended,port_match hQ h.start_pos ht he hs (hz.trans hb),sub_self,
    smul_zero,add_zero,pulled,(room t).right,he]

theorem Input.build (h : Input A H B₀ B₁ room d b c) :
    ∃ B : Solid, ∃ r > (0:ℝ), r ≤ b ∧ Output A H B₀ B₁ room d c r B := by
  obtain ⟨G,hg⟩ := h.filling
  obtain ⟨Q,hQ⟩ := select_ports h hg
  have hs := pulled_smooth h hg
  obtain ⟨δ,hδ,hr⟩ := rank_strip hs hQ
  let R := min b (min (δ/2) 1)
  have hR : 0 < R := lt_min h.start_pos (lt_min (half_pos hδ) zero_lt_one)
  have hb : R ≤ b := min_le_left _ _
  have h1 : R ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hd : R < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  let β : ContDiffBump (0:Section) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hb' : β.rOut ≤ b := hb
  have hnew := blended_smooth hs hQ.smooth β
  refine ⟨restored room G Q β,β.rIn,β.rIn_pos,β.rIn_lt_rOut.le.trans hb',?_,
    restored_end h hQ hb' zero_mem hg.left h.left.straight,
    restored_end h hQ hb' one_mem hg.right h.right.straight,?_,?_,?_,?_⟩
  · exact h.world.comp (contDiff_fst.prodMk hnew)
  · intro t ht q hq
    rcases le_total R |q| with hq'|hq'
    · rw [restored_fixed (h:=show β.rOut ≤ ‖((q,0):Section)‖ from hq'.trans
        (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _)),hg.axis t ht q hq]
    · rw [restored,blended,hQ.axis ht,pulled_axis h hg ht hq (hq'.trans hb),sub_self,
        smul_zero,add_zero,h.start t ht q (hq'.trans hb)]
  · intro t ht p hp
    have hn : β.rOut ≤ ‖((1,p):Section)‖ := h1.trans (by
      rw [Prod.norm_def,Real.norm_eq_abs,abs_one]; exact le_max_left _ _)
    rw [restored_fixed hn,hg.foot t ht _ hp]
  · intro t ht q hq
    have hi := splice_rank h hg hQ hb'
      (fun _ hq' => hr _ (lt_of_le_of_lt hq' hd)) ht hq
    exact WallSwitch.rank_comp (slice_smooth hnew t).contDiffAt (room t).smooth.contDiffAt hi
      ((room t).forward.rank _)
  · intro t ht
    obtain ⟨T,hT,he⟩ := hQ.Eucl _ ht
    refine ⟨T,hT,fun z hq hp => ?_⟩
    have hn : ‖z‖ ≤ β.rIn := by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_le hq hp
    rw [restored,blended_inside _ _ _ _ hn,he]
    rfl

end SphereQ.Sleeves
end
#print axioms SphereQ.Sleeves.Input.build
