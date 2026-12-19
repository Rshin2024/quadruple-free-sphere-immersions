import ConvertClear
import ConvertFeet

/-!
# Valid and sized stationary placements for the event endpoint

All geometry is pulled back by an arbitrary smooth ambient chart. This
keeps the construction valid for the physical, generally non-Euclidean
chart returned by the inverse function theorem.
-/

noncomputable section
open Set Filter Function Metric ChartMovie ChartMovie.Pasting MarkedDisks
open ChartMovie.Crossing (Covered codes)
open scoped ContDiff Topology Manifold
namespace SphereQ.Convert
open Tubes (J Section Width Placement)
open Attachments (Kit Valid Sized Fits Represents Stations direction)
open WallSwitch (Ambient)

def room (C : Ambient) (L : ℝ) : Ambient where
  toWorld X := C.toWorld (pole L + X)
  toLocal X := C.toLocal X - pole L
  smooth := C.smooth.comp (contDiff_const.add contDiff_id)
  inverse_smooth := C.inverse_smooth.sub contDiff_const
  left X := by
    change C.toLocal (C.toWorld (pole L + X)) - pole L = X
    rw [C.left,add_sub_cancel_left]
  right X := by
    change C.toWorld (pole L + (C.toLocal X - pole L)) = X
    rw [add_sub_cancel,C.right]

def kit (C : Ambient) (a : Fin 3 → ℝ) (L : ℝ) (α : Placement) : Kit where
  foot := α
  tube i := C.toWorld ∘ solid a L i
  room := room C L
  stop := stop L
  rim := rim L

def Inside (u : U) (C : Ambient) (L : ℝ) :=
  ∀ X, normSq X ≤ (60*L)^2 → C.toWorld X ∈ u

variable {C : Ambient} {a : Fin 3 → ℝ} {L η : ℝ} {α : Placement}
  {F : Movie} {U : J → Set S} {u : SphereQ.U} {c : Codes}

theorem kit_center (C : Ambient) (a : Fin 3 → ℝ) (L : ℝ) (α : Placement) :
    (kit C a L α).center = C.toWorld (pole L) := by
  change C.toWorld (pole L + 0) = _
  rw [add_zero]

theorem kit_axis (C : Ambient) (a : Fin 3 → ℝ) (L : ℝ) (α : Placement)
    (z : Stations (stop L)) :
    (kit C a L α).axis z = C.toWorld (localAxis a L z) := rfl

theorem stop_long (hL : 0 < L) (i : J) : L ≤ stop L i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change L ≤ stop L 3
    rw [stop,split_last]
    linarith
  · rw [stop,split_first]

theorem fits_bounds (hL : 0 < L) (i : J) :
    3*Tubes.rad L i + join L i < stop L i + Tubes.shift L i ∧
    2*Tubes.rad L i < join L i ∧ join L i < rim L i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change 3*(L/10000)+L/2 < 20*L+L/10000 ∧
      2*(L/10000) < L/2 ∧ L/2 < L
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hn : j.castSucc ≠ (3 : J) := Fin.castSucc_ne_last j
    simp only [join,stop,rim,Tubes.rad,Tubes.shift,split_first,if_neg hn]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem kit_sized (hc : Covered F U a L) (hu : Inside u C L) (α : Placement) :
    Sized u (C.toWorld ∘ F 2) (kit C a L α) (join L) L := by
  have hL := hc.positive
  refine ⟨hL,stop_long hL,fun i => (fits_bounds hL i).1,fun i => (fits_bounds hL i).2.1,
    fun i => (fits_bounds hL i).2.2,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨T,hT,he⟩ := port_equiv hc.signs i
    refine ⟨T,hT,?_⟩
    intro z hz _
    change C.toWorld (solid a L i z) = C.toWorld (pole L + T z)
    rw [he,solid_rigid hc.signs hL i z hz]
  · intro x
    change _ < normSq (C.toLocal (C.toWorld (F 2 x)) - pole L)
    rw [C.left]
    exact old_clear hc x
  · intro i q hq
    change _ < normSq (C.toLocal (C.toWorld (solid a L i (q,0))) - pole L)
    rw [C.left]
    exact core_clear hc.signs hL i hq.1
  · exact fun X hx => hu _ (reserved_small hx)


theorem kit_valid (hc : Covered F U a L) (hu : Inside u C L)
    (hα : Feet (codes F U a L) L α) :
    Valid u (C.toWorld ∘ F 2) (kit C a L α) := by
  have hL := hc.positive
  have ha := hc.signs
  have hs := kit_sized hc hu α
  constructor
  · exact fun i => hL.trans_le (stop_long hL i)
  · exact fun _ => hL
  · exact hα.smooth
  · intro i p hp
    have he : (C.toWorld ∘ F 2) ∘ α i =ᶠ[𝓝 p] C.toWorld ∘ old a L i := by
      filter_upwards [continuous_norm.continuousAt.eventually_mem
        (gt_mem_nhds (show ‖p‖ < L from hp))] with v hv
      exact congrArg C.toWorld (hα.original hc.chart i v (le_of_lt hv))
    change Injective (fderiv ℝ ((C.toWorld ∘ F 2) ∘ α i) p)
    rw [he.fderiv_eq]
    exact WallSwitch.rank_comp (old_smooth a L i).contDiffAt C.smooth.contDiffAt
      (old_rank a L i p) (C.forward.rank _)
  · exact hα.disjoint
  · exact fun i => C.smooth.comp (solid_smooth ha L i)
  · intro i q hq
    change Injective (fderiv ℝ (C.toWorld ∘ solid a L i) (q,0))
    exact WallSwitch.rank_comp (solid_smooth ha L i).contDiffAt C.smooth.contDiffAt
      (solid_rank ha hL i hq.1) (C.forward.rank _)
  · intro i p hp
    exact congrArg C.toWorld ((solid_base ha hL i p).trans (hα.original hc.chart i p hp).symm)
  · refine ⟨L/20,by positivity,?_⟩
    intro i
    obtain ⟨T,hT,h⟩ := hs.straight i
    exact ⟨T,hT,fun z hz hp => h z (by linarith) (by linarith)⟩
  · rw [kit_center]
    exact hu _ (by simp [normSq,pole]; nlinarith [sq_nonneg L])
  · intro x he
    have hh := hs.old_clear x
    rw [he,Kit.center,(kit C a L α).room.left] at hh
    simp [normSq] at hh
    exact (sq_nonneg _).not_gt hh
  · intro z he
    change C.toWorld (localAxis a L z) = _ at he
    rw [kit_center] at he
    have hm : localAxis a L z = pole L := C.forward.inj he
    have hq : 0 < z.val.2 := z.property.1
    by_cases hq' : z.val.2 < L/10
    · have hv := solid_rigid ha hL z.val.1 (z.val.2,0)
        (by change |z.val.2| < _; rwa [abs_of_pos hq])
      change solid a L z.val.1 (z.val.2,0) = pole L at hm
      rw [hv,add_eq_left] at hm
      have hlen := port_length ha z.val.1 (z.val.2,0)
      rw [hm] at hlen
      simp [normSq] at hlen
      exact (sq_pos_of_pos hq).ne hlen
    · have hh := core_clear ha hL z.val.1 (le_of_not_gt hq')
      change _ < normSq (localAxis a L z - pole L) at hh
      rw [hm,sub_self] at hh
      simp [normSq] at hh
      exact (sq_nonneg _).not_gt hh
  · intro z
    exact hu (localAxis a L z)
      ((core_bounds ha hL _ z.property).2.trans (by nlinarith [sq_nonneg L]))
  · exact compatible_map (local_compatible hc) C.forward.inj

theorem kit_fits (hc : Covered F U a L) (hu : Inside u C L) (α : Placement) :
    Fits (kit C a L α) (join L) := (kit_sized hc hu α).fits

end SphereQ.Convert
end
#print axioms SphereQ.Convert.kit_sized
#print axioms SphereQ.Convert.kit_valid
