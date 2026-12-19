import FingerMarked
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sufficient thickness from the unthickened marked axis

The scale can be chosen after a framed axis and a foot germ have been
specified. We use no injectivity or clearance on a solid set as input
to this result. Compactness and the local inverse theorem supply both.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Tubes (Section)

def spine (d : ℝ) : Set Section := Icc 0 d ×ˢ {0}

structure Core (u : U) (f : Map) where
  stop : ℝ
  positive : 0 < stop
  good : Good u f
  finite : (SphereQ.Access.tripleValues f).Finite
  foot : P → S
  smooth_foot : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ foot
  tube : Section → Y
  smooth : ContDiff ℝ ∞ tube
  rank : ∀ z ∈ spine stop, Injective (fderiv ℝ tube z)
  embedded : InjOn tube (spine stop)
  inside : ∀ z ∈ spine stop, tube z ∈ u
  base : ∀ᶠ p in 𝓝 (0:P), tube (stop,p) = f (foot p)
  points : Fin 3 → S
  mark : Mark f (tube 0) points
  clearance : ∀ z ∈ spine stop, Three f (tube z) → z = 0
  round : ∃ T : Section ≃L[ℝ] Y, (∀ z, normSq (T z) = z.1^2 + ‖z.2‖^2) ∧
    ∀ᶠ z in 𝓝 (0:Section), tube z = tube 0 + T z

variable {u : U} {f : Map}
namespace Core
variable (K : Core u f)

theorem start : (0:Section) ∈ spine K.stop :=
  ⟨⟨le_rfl,K.positive.le⟩,rfl⟩

theorem compact : IsCompact (spine K.stop) := isCompact_Icc.prod isCompact_singleton

theorem local_injective (z : Section) (hz : z ∈ spine K.stop) :
    ∃ U ∈ 𝓝 z, InjOn K.tube U := by
  have hs := K.smooth.contDiffAt (x:=z)
  obtain ⟨A,ha⟩ := derivative_equiv hs (K.rank _ hz) (by simp [Section,Y,P,Module.finrank_prod])
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hs.toOpenPartialHomeomorph K.tube ha hn
  exact ⟨e.source,e.open_source.mem_nhds (hs.mem_toOpenPartialHomeomorph_source ha hn),e.injOn⟩

theorem thick (hu : IsOpen u) :
    ∃ δ > (0:ℝ), InjOn K.tube (thickening δ (spine K.stop)) ∧
      ∀ z ∈ thickening δ (spine K.stop),
        Injective (fderiv ℝ K.tube z) ∧ K.tube z ∈ u ∧
        (Three f (K.tube z) → z = 0) := by
  let B := (SphereQ.Access.tripleValues f) \ {K.tube 0}
  have hc : IsClosed B := (K.finite.sdiff).isClosed
  obtain ⟨V,hV,hs,hi⟩ := K.embedded.exists_isOpen_superset K.compact
    (fun _ _ => K.smooth.continuous.continuousAt) K.local_injective
  let W := {z | Injective (fderiv ℝ K.tube z)} ∩
    K.tube ⁻¹' (u ∩ Bᶜ)
  have ho : IsOpen W :=
    (ContinuousLinearMap.isOpen_injective.preimage
      (K.smooth.continuous_fderiv (by simp))).inter
      ((hu.inter hc.isOpen_compl).preimage K.smooth.continuous)
  have he : spine K.stop ⊆ V ∩ W := by
    intro z hz
    refine ⟨hs hz,K.rank _ hz,K.inside _ hz,?_⟩
    rintro ⟨hm,hx⟩
    exact hx (congrArg K.tube (K.clearance z hz hm))
  obtain ⟨δ,hδ,hd⟩ := K.compact.exists_thickening_subset_open (hV.inter ho) he
  have hin := hi.mono (hd.trans inter_subset_left)
  refine ⟨δ,hδ,hin,fun z hz =>
    ⟨(hd hz).2.1,(hd hz).2.2.1,fun ht => ?_⟩⟩
  apply hin hz (self_subset_thickening hδ _ K.start)
  by_contra h
  exact (hd hz).2.2.2 ⟨ht,h⟩

end Core
end SphereQ.Finger
end
#print axioms SphereQ.Finger.Core.thick
