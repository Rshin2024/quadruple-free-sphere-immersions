import SphereMaps
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The compact-open smooth topology on maps from the unit sphere

We topologize smooth maps by their values and all derivatives in all
stereographic charts, using the compact-open topology in each factor.
We include the first derivative explicitly to simplify evaluation.
-/
noncomputable section
open Set Filter Metric Function
open scoped ContDiff Topology Manifold
namespace SphereQ

abbrev param (x : S) := (chartAt P x).symm
abbrev ctr (x : S) := chartAt P x x

theorem param_target (x : S) : (chartAt P x).target = univ := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (-x)

theorem param_smooth (x : S) : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (param x) := by
  have h : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (param x) (chartAt P x).target :=
    contMDiffOn_chart_symm
  rw [param_target, contMDiffOn_univ] at h
  exact h

@[simp] theorem param_center (x : S) : param x (ctr x) = x :=
  (chartAt P x).left_inv (mem_chart_source P x)

structure Surface where
  map : Map
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ map

namespace Surface
variable {T : Type*} [TopologicalSpace T] {g : T → Surface}

def rep (f : Surface) (x : S) := f.map ∘ param x

theorem rep_smooth (f : Surface) (x : S) : ContDiff ℝ ∞ (f.rep x) :=
  (f.smooth.comp (param_smooth x)).contDiff

abbrev Range := C(S,Y) × (S → C(P,P →L[ℝ] Y)) × ((n : ℕ) → S → C(P, P [×n]→L[ℝ] Y))

def info (f : Surface) : Range :=
  (⟨f.map,f.smooth.continuous⟩,
    fun x => ⟨_,(f.rep_smooth x).continuous_fderiv (by simp)⟩,
    fun n x => ⟨_,(f.rep_smooth x).continuous_iteratedFDeriv (m:=n) (mod_cast le_top)⟩)

instance : TopologicalSpace Surface := TopologicalSpace.induced info inferInstance

theorem cont_info : Continuous info := continuous_induced_dom

theorem eval : Continuous (fun z : Surface × S => z.1.map z.2) :=
  (cont_info.fst.comp continuous_fst).eval continuous_snd

theorem deriv_eval (x : S) :
    Continuous (fun z : Surface × P => fderiv ℝ (z.1.rep x) z.2) :=
  (((continuous_apply x).comp cont_info.snd.fst).comp continuous_fst).eval continuous_snd

end Surface

theorem spatial_smooth {F : Movie} (h : Smooth F) (x : S) :
    ContDiff ℝ ∞ (fun z : ℝ × P => F z.1 (param x z.2)) := by
  have h1 : ContMDiff 𝓘(ℝ,ℝ × P) 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ P) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ,ℝ × P) 𝓘(ℝ,P) ∞ (@Prod.snd ℝ P) := contDiff_snd.contMDiff
  exact (ContMDiff.comp h (h1.prodMk ((param_smooth x).comp h2))).contDiff

theorem deriv_joint {G : ℝ × P → Y} (hg : ContDiff ℝ ∞ G) :
    Continuous (fun z : ℝ × P => fderiv ℝ (fun p => G (z.1,p)) z.2) := by
  let i := ContinuousLinearMap.inr ℝ ℝ P
  have heq (z : ℝ × P) :
      fderiv ℝ (fun p => G (z.1,p)) z.2 = (fderiv ℝ G z).comp i := by
    have hd : HasFDerivAt (fun p => (z.1,p)) i z.2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
    exact (((hg.differentiable (by simp)) z).hasFDerivAt.comp z.2 hd).fderiv
  simp_rw [heq]
  exact (hg.continuous_fderiv (by simp)).clm_comp continuous_const

theorem higher_joint {G : ℝ × P → Y} (hg : ContDiff ℝ ∞ G) (n : ℕ) :
    Continuous (fun z : ℝ × P => iteratedFDeriv ℝ n (fun p => G (z.1,p)) z.2) := by
  let i := ContinuousLinearMap.inr ℝ ℝ P
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F:=Y) (fun _ : Fin n => i)
  have heq (z : ℝ × P) :
      iteratedFDeriv ℝ n (fun p => G (z.1,p)) z.2 = A (iteratedFDeriv ℝ n G z) := by
    let a := (z.1,(0 : P))
    let g := fun w => G (a+w)
    have hs : ContDiff ℝ ∞ g := hg.comp (contDiff_const.add contDiff_id)
    rw [show (fun p => G (z.1,p)) = g ∘ i by funext p; simp [g,a,i]]
    rw [i.iteratedFDeriv_comp_right hs z.2 (mod_cast le_top)]
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left]
    have hh : a+i z.2 = z := by simp [a,i]
    rw [hh]
    rfl
  simp_rw [heq]
  exact A.continuous.comp (hg.continuous_iteratedFDeriv (mod_cast le_top))

def slices {F : Movie} (h : Smooth F) (t : ℝ) : Surface := ⟨F t, h.slice t⟩

theorem slices_continuous {F : Movie} (h : Smooth F) : Continuous (slices h) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact ContinuousMap.continuous_of_continuous_uncurry _ h.cont
  · exact continuous_pi fun x =>
      ContinuousMap.continuous_of_continuous_uncurry _ (deriv_joint (spatial_smooth h x))
  · exact continuous_pi fun n => continuous_pi fun x =>
      ContinuousMap.continuous_of_continuous_uncurry _ (higher_joint (spatial_smooth h x) n)

end SphereQ
end
#print axioms SphereQ.slices_continuous
