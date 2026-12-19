import ParityEnds
import ParityCompact
import Mathlib.Data.ZMod.Basic

/-! # The seven face counts have even total -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

structure Packet (F G : Movie) (H : Sheet) (h : Height) : Prop where
  first : Regular F
  second : Regular G
  transverse : TransverseOn F 0 1
  other : TransverseOn G 0 1
  start : Free (F 0)
  finish : Free (F 1)
  movie : Deformation F G H
  ordered : Generic H h

variable {H : Sheet} {h : Height} {z : E} {F G : Movie}
  {b : Bool} {i j : Wall}

theorem dimensions : Module.finrank ℝ (Z × ℝ) = Module.finrank ℝ E := by
  simp [Z,E,Points,V,Y,Module.finrank_prod,Module.finrank_pi_fintype]

def orient : (Z × ℝ) ≃L[ℝ] E :=
  (LinearEquiv.ofFinrankEq _ _ dimensions).toContinuousLinearEquiv

theorem score_ne {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (b : Bool) : score b x ≠ 0 := by
  rw [ne_eq,score_zero]
  cases b
  · exact hx.1.ne'
  exact hx.2.ne

theorem Packet.no_time (P : Packet F G H h) (hz : z ∈ block H h) (b : Bool) :
    tests h (.inr (.inl b)) z ≠ 0 :=
  score_ne (time_interior P.movie P.start P.finish hz) b

theorem Packet.single (P : Packet F G H h) (i j : Wall)
    (z : E) (hz : z ∈ block H h) (hi : tests h i z = 0) (hj : tests h j z = 0) :
    i = j := by
  rcases i with a|a|k <;> rcases j with b|b|l
  · have he := (score_zero.mp hi).symm.trans (score_zero.mp hj)
    cases a <;> cases b <;> simp [endAt] at he ⊢
  · exact (P.no_time hz b hj).elim
  · exact (score_ne (tie_interior P.ordered hz hj) a hi).elim
  · exact (P.no_time hz a hi).elim
  · exact (P.no_time hz a hi).elim
  · exact (P.no_time hz a hi).elim
  · exact (score_ne (tie_interior P.ordered hz hi) b hj).elim
  · exact (P.no_time hz b hj).elim
  obtain ⟨hr,he,_,_,_⟩ := mem_block.mp hz
  have hkl := P.ordered.two z hr (tie_interior P.ordered hz hi)
    (time_interior P.movie P.start P.finish hz) he k l hi hj
  rw [hkl]

theorem Packet.rank (P : Packet F G H h) (i : Wall)
    (z : E) (hz : z ∈ block H h) (hi : tests h i z = 0) :
    Injective ((fderiv ℝ (residual H) z).prod (fderiv ℝ (tests h i) z)) := by
  rcases i with b|b|k
  · cases b
    · exact left_rank P.movie hz P.first P.transverse hi
    exact right_rank P.movie hz P.second P.other (score_zero.mp hi)
  · exact (P.no_time hz b hi).elim
  obtain ⟨hr,he,_,_,_⟩ := mem_block.mp hz
  exact P.ordered.one z hr (tie_interior P.ordered hz hi)
    (time_interior P.movie P.start P.finish hz) he _ hi

theorem Packet.finite (P : Packet F G H h) (i : Wall) : (edge H h i).Finite :=
  Boundary.face_finite orient open_region (smooth_residual P.movie)
    (fun k => (smooth_tests P.ordered k).contDiffOn) (compact_block P.movie P.ordered)
    i (P.rank i)

theorem charge_mod (hf : (edge H h i).Finite) :
    (Boundary.charge orient region (residual H) (tests h) i : ZMod 2) =
      ((edge H h i).ncard : ZMod 2) := by
  classical
  let f := Boundary.contribution orient region (residual H) (tests h) i
  have hs : support f ⊆ (hf.toFinset : Set E) := by
    rw [Boundary.contribution_support,Set.Finite.coe_toFinset]
    exact subset_rfl
  rw [Boundary.charge_eq,finsum_eq_sum_of_support_subset f hs,Int.cast_sum,
      ncard_eq_toFinset_card _ hf]
  have hh : ∀ z ∈ hf.toFinset, (f z : ZMod 2) = 1 := by
    intro z hz
    have he : z ∈ Boundary.face region (residual H) (tests h) i := hf.mem_toFinset.mp hz
    unfold f Boundary.contribution
    rw [if_pos he,Boundary.sign]
    split <;> decide
  rw [Finset.sum_congr rfl hh]
  simp

theorem Packet.balance (P : Packet F G H h) :
    ∑ i : Wall, ((edge H h i).ncard : ZMod 2) = 0 := by
  have hs := Boundary.signed_boundary orient open_region (smooth_residual P.movie)
    (fun k => (smooth_tests P.ordered k).contDiffOn)
    (compact_block P.movie P.ordered) P.single P.rank
  have hh := congrArg (fun k : ℤ => (k : ZMod 2)) hs
  rw [Int.cast_sum,Int.cast_zero] at hh
  exact (Finset.sum_congr rfl (fun i _ => (charge_mod (P.finite i)).symm)).trans hh

end SphereQ.Parity
end
#print axioms SphereQ.Parity.Packet.balance
