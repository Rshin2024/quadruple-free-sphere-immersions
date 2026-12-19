import SmaleConnectivity

/-!
# The differential of a moving sphere as a family of tangent maps

Use the Euclidean target jet bundle of the sphere eversion library.
No global trivialization of the sphere's tangent bundle is required.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


abbrev Params := ℝ × ℝ
abbrev Square := (𝓘(ℝ,ℝ)).prod (𝓘(ℝ,ℝ))
abbrev Box := Square.prod (𝓡 2)
abbrev Fibre := ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] V
abbrev Family := ℝ → Fibre
abbrev Jet := Bundle.TotalSpace (P →L[ℝ] V)
  (fun x : S => TangentSpace (𝓡 2) x →L[ℝ] (Bundle.Trivial S V) x)
abbrev Model := (𝓡 2).prod (𝓘(ℝ,P →L[ℝ] V))

def packet (A : Fibre) (x : S) : Jet := ⟨x,A x⟩

def mono (A : Fibre) := ∀ x, Injective (A x)
def smooth (A : Family) :=
  ContMDiff Scene Model ∞ (fun z : ℝ × S => packet (A z.1) z.2)
def smooth₂ (A : Params → Fibre) :=
  ContMDiff Box Model ∞ (fun z : Params × S => packet (A z.1) z.2)

def derivative (f : Map) : Fibre := fun x => mvfderiv (𝓡 2) (vector ∘ f) x
def fromMat (A : S → Mat) : Fibre := fun x =>
  (A x).comp (mvfderiv (𝓡 2) unit x)
def fromPath (A : ℝ → S → Mat) : Family := fun t => fromMat (A t)
def slopes (F : Movie) : Family := fun t => derivative (F t)

theorem from_mono {A : S → Mat} (hi : BundleMono A) : mono (fromMat A) :=
  inject_on_tangent hi

theorem from_smooth {A : ℝ → S → Mat} (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry A)) :
    smooth (fromPath A) :=
  (familyTwist (drop (oneJetExtSec ⟨unit,unit_smooth⟩)) (uncurry A) hs).contMDiff

theorem from_smooth₂ {A : Params × S → Mat} (hs : ContMDiff Box 𝓘(ℝ,Mat) ∞ A) :
    smooth₂ (fun p => fromMat (fun x => A (p,x))) :=
  (familyTwist (drop (oneJetExtSec ⟨unit,unit_smooth⟩)) A hs).contMDiff

theorem derivative_mono {f : Map} (hf : Imm f) : mono (derivative f) :=
  (coords_to_immersion f hf).diff_injective

def gradient (f : Map) : S → Mat := radialD (vector ∘ f)

theorem gradient_eq {f : Map} (hf : Imm f) : fromMat (gradient f) = derivative f :=
  funext (radialD_tangent (coords_to_immersion f hf).contMDiff)

theorem gradient_mono {f : Map} (hf : Imm f) : BundleMono (gradient f) :=
  radialD_mono (coords_to_immersion f hf).contMDiff (derivative_mono hf)

theorem gradient_zero {f : Map} (hf : Imm f) (x : S) : gradient f x x.val = 0 :=
  annihilates (coords_to_immersion f hf).contMDiff x

def vertical (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.inr ℝ E V

theorem gradient_smooth {F : Movie} (hf : Smooth F) :
    ContMDiff Scene 𝓘(ℝ,Mat) ∞ (fun z : ℝ × S => gradient (F z.1) z.2) := by
  let G := fun z : ℝ × V => vector (F z.1 (radial z.2))
  let arg := fun z : ℝ × S => (z.1,unit z.2)
  have hg (z : ℝ × S) : ContDiffAt ℝ ∞ G (arg z) := by
    have h₁ : ContMDiff 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ) ∞ Prod.fst := contDiff_fst.contMDiff
    have h₂ : ContMDiff 𝓘(ℝ,ℝ × V) 𝓘(ℝ,V) ∞ Prod.snd := contDiff_snd.contMDiff
    have hr := (radial_smooth z.2).comp (arg z) (f:=Prod.snd) (h₂ (arg z))
    exact ((vector.contMDiff.comp hf) _ |>.comp (arg z) ((h₁ _).prodMk hr)).contDiffAt
  have hh : ContMDiff Scene 𝓘(ℝ,ℝ × V) ∞ arg :=
    contMDiff_fst.prodMk_space (unit_smooth.comp contMDiff_snd)
  have hs : ContMDiff Scene 𝓘(ℝ,(ℝ × V) →L[ℝ] V) ∞ (fderiv ℝ G ∘ arg) :=
    fun z => ((hg z).fderiv_right (by simp)).contMDiffAt.comp z (hh z)
  have he (z : ℝ × S) : gradient (F z.1) z.2 =
      (fderiv ℝ G (arg z)).comp (vertical ℝ) := by
    have hj : HasFDerivAt (fun v => (z.1,v)) (vertical ℝ) (unit z.2) :=
      (hasFDerivAt_const z.1 _).prodMk (hasFDerivAt_id _)
    exact (((hg z).differentiableAt (by simp)).hasFDerivAt.comp (unit z.2) (f:=Prod.mk z.1) hj).fderiv
  simp_rw [he]
  exact hs.clm_comp contMDiff_const

theorem slopes_smooth {F : Movie} (hf : Regular F) : smooth (slopes F) := by
  have h : slopes F = fromPath (fun t => gradient (F t)) :=
    funext (fun t => (gradient_eq (hf.2 t)).symm)
  rw [h]
  exact from_smooth (gradient_smooth hf.1)

theorem smooth₂_left {A : Params → Fibre} (h : smooth₂ A) (s : ℝ) :
    smooth (fun t => A (s,t)) := by
  have he : ContMDiff Scene Box ∞ (fun z : ℝ × S => ((s,z.1),z.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  exact ContMDiff.comp h he

theorem smooth₂_comp {A : Params → Fibre} (h : smooth₂ A) {r : Params → Params}
    (hr : ContMDiff Square Square ∞ r) : smooth₂ (A ∘ r) :=
  ContMDiff.comp h ((hr.comp contMDiff_fst).prodMk contMDiff_snd)

theorem smooth_up {A : Family} (h : smooth A) {r : Params → ℝ}
    (hr : ContMDiff Square 𝓘(ℝ,ℝ) ∞ r) : smooth₂ (A ∘ r) :=
  ContMDiff.comp h ((hr.comp contMDiff_fst).prodMk contMDiff_snd)

end SphereQ.Loops
end
