import MountSigned
import SphereEvents

/-!
# Ordinary trace events on the connected source

The spatial chart taking physical coordinates back to the experiment
is a diffeomorphism. Composing the polynomial level functions with it
gives four genuine conormal rows annihilating the derivatives of the
actual sphere parametrizations, including their time derivatives.
-/

noncomputable section
namespace Mount.Window
open Set Filter Topology Function
open TestSpheres (Pt Param z residual Ready fourDistinct)
open SphereQ (S U Map Movie Ordinary)
open ChartMovie.Crossing (World Levels Patch traceMap onPatch Transverse)
open scoped ContDiff

variable {f : Map} {x y : S} {u : U} (W : Window f x u) {X : Pt}
  {n : ℕ} {γ : ℝ → Param} {b : Signs} {a : Fin 4 → Fin 5} {τ : ℝ}

def pull (X : Pt) (w : World) : World :=
  (w.1,W.localPoint (W.world X + w.2) - X)

def push (X : Pt) (w : World) : World :=
  (w.1,W.world (X + w.2) - W.world X)

theorem pull_chart (X : Pt) : WallSwitch.Chart (W.pull X) := by
  apply WallSwitch.Chart.of_inverse (r := W.push X)
  · exact contDiff_fst.prodMk ((W.local_chart.smooth.comp
      (contDiff_const.add contDiff_snd)).sub contDiff_const)
  · exact contDiff_fst.prodMk ((W.world_chart.smooth.comp
      (contDiff_const.add contDiff_snd)).sub contDiff_const)
  · intro w
    simp [pull,push]

theorem pull_zero (X : Pt) : W.pull X 0 = 0 := by simp [pull]

theorem pull_time (X : Pt) (w : World) : (fderiv ℝ (W.pull X) 0 w).1 = w.1 := by
  have h := ((W.pull_chart X).smooth.differentiable (by simp) 0).hasFDerivAt
  have hh := ((hasFDerivAt_fst (𝕜 := ℝ) (p := W.pull X 0)).comp 0 h).fderiv
  change fderiv ℝ (Prod.fst : World → ℝ) 0 = _ at hh
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := (0:World))).fderiv] at hh
  exact DFunLike.congr_fun hh.symm w

theorem pull_transverse {G : World → Levels} (hg : Transverse G) (X : Pt) :
    Transverse (G ∘ W.pull X) := by
  have hc := W.pull_chart X
  have hz := W.pull_zero X
  have hsm : ChartMovie.Crossing.Smooth0 (W.pull X) := Eventually.of_forall fun _ =>
    hc.smooth.contDiffAt
  have hs := hg.smooth.comp hsm hz
  have hd : DifferentiableAt ℝ G (W.pull X 0) := by
    rw [hz]; exact hg.smooth.at_zero.differentiableAt (by simp)
  have he := fderiv_comp 0 hd (hc.smooth.differentiable (by simp) 0)
  rw [hz] at he
  refine ⟨by rw [comp_apply,hz,hg.zero],hs,?_,?_⟩
  · rw [he]
    exact hg.full.comp (hc.rank _)
  · rw [he]
    intro i v hv
    let B := fderiv ℝ (W.pull X) 0
    have ht : B (0,v) = (0,(B (0,v)).2) := Prod.ext (W.pull_time X (0,v)) rfl
    have hv' : (B (0,v)).2 = 0 := by
      apply hg.triples i
      intro j hj
      rw [← ht]
      exact hv j hj
    have hb : B (0,v) = 0 := ht.trans (Prod.ext rfl hv')
    have hzero : ((0:ℝ),v) = 0 := hc.rank 0 (hb.trans (map_zero B).symm)
    exact congrArg Prod.snd hzero

def equations (γ : ℝ → Param) (τ : ℝ) (X : Pt) (a : Fin 4 → Fin 5) (b : Signs) :=
  TestSpheres.levels γ τ X (z ∘ a) (TestSpheres.orientation ∘ b ∘ a) ∘ W.pull X

theorem derivative_zero {G : World → Levels} {m : Patch → Pt} {i : Fin 4}
    (hg : Transverse G) (hm : ContDiff ℝ ∞ m) (hz : m 0 = 0)
    (he : ∀ᶠ p in 𝓝 0, G (traceMap m p) i = 0) (v : Patch) :
    fderiv ℝ G 0 (fderiv ℝ (traceMap m) 0 v) i = 0 := by
  let P : Levels →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have ht : traceMap m 0 = 0 := Prod.ext rfl hz
  have htm : ContDiff ℝ ∞ (traceMap m) := contDiff_fst.prodMk hm
  have hG : DifferentiableAt ℝ G (traceMap m 0) := by
    rw [ht]; exact hg.smooth.at_zero.differentiableAt (by simp)
  have hp : P ∘ G ∘ traceMap m =ᶠ[𝓝 0] fun _ => (0:ℝ) := he
  have eq := hp.fderiv_eq (𝕜 := ℝ)
  have hm' := htm.differentiable (by simp) 0
  rw [fderiv_comp _ P.differentiableAt (hG.comp 0 hm'),P.fderiv,
    fderiv_comp _ hG hm',ht,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (0:Patch)).fderiv] at eq
  exact DFunLike.congr_fun eq v


theorem conormal (hf : SphereQ.Imm f) (hc : ContDiff ℝ ∞ γ)
    (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ht : Transverse (W.equations γ τ X a b)) (i : Fin 4)
    (hl : W.label y = some (a i)) (hy : W.run 0 n γ b τ y = W.world X) (v : Patch) :
    fderiv ℝ (W.equations γ τ X a b) 0
      (fderiv ℝ (traceMap (onPatch (SphereQ.based (W.run 0 n γ b) τ (W.world X))
        (SphereQ.param y))) 0 v) i = 0 := by
  let F := W.run 0 n γ b
  let m := onPatch (SphereQ.based F τ (W.world X)) (SphereQ.param y)
  have hr : SphereQ.Regular F := W.regular_run hf hc (fun t => ready_stage (hp t) 0 n) b
  have hm : ContDiff ℝ ∞ m := SphereQ.spatial_smooth (hr.based τ (W.world X)).1 y
  have hz : m 0 = 0 := by
    change W.run 0 n γ b (τ + 0) (SphereQ.param y 0) - W.world X = 0
    rw [add_zero,SphereQ.at_center,hy,sub_self]
  refine derivative_zero ht hm hz ?_ v
  have h1 : Tendsto (fun p : Patch => SphereQ.param y p.2) (𝓝 0) (𝓝 y) := by
    have h := ((SphereQ.param_smooth y).continuous.comp (continuous_snd (X := ℝ))).tendsto 0
    simpa [Function.comp_def] using h
  have h2 : Tendsto (fun p : Patch => W.localPoint (W.world X + m p)) (𝓝 0) (𝓝 X) := by
    have h := (W.local_chart.smooth.continuous.comp
      ((continuous_const (y := W.world X)).add hm.continuous)).tendsto 0
    simpa [Function.comp_def,Pi.add_def,hz] using h
  filter_upwards [h1.eventually ((W.label_open hf (a i)).eventually_mem hl),
    h2.eventually (study_open.eventually_mem hx)] with p htag hs
  let Z := W.localPoint (W.world X + m p)
  have hZ : W.run 0 n γ b (τ+p.1) (SphereQ.param y p.2) = W.world Z := by
    rw [show Z = _ from rfl,W.world_local]
    change F (τ+p.1) (SphereQ.param y p.2) =
      W.world X + (F (τ+p.1) (SphereQ.param y p.2) - W.world X)
    rw [add_sub_cancel]
  obtain ⟨j,hj,_,he⟩ := (W.world_fibre (ready_stage (hp _) 0 n).config b hs hZ).2
  have hji : j = a i := Option.some.inj (hj.symm.trans htag)
  rw [hji] at he
  simp only [equations,Function.comp_apply,TestSpheres.levels,pull,traceMap,add_sub_cancel]
  rw [he,mul_zero]

theorem ordinary (hf : SphereQ.Imm f) (hc : ContDiff ℝ ∞ γ)
    (hp : ∀ t, Ready (γ t)) (hx : study X) (ha : Injective a)
    (ht : Transverse (TestSpheres.levels γ τ X (z ∘ a) (TestSpheres.orientation ∘ b ∘ a)))
    (hh : ∀ i, Active 0 n i ∧ residual (γ τ) X (z i) = 0 ↔ ∃ j, a j = i)
    (hu : ∀ Y, fourDistinct (W.run 0 n γ b τ) Y → Y = W.world X) :
    ∃ p, (∀ j, W.label (p j) = some (a j)) ∧
      Ordinary (W.run 0 n γ b) τ (W.world X) p (fderiv ℝ (W.equations γ τ X a b) 0) := by
  have h := ready_stage (hp τ) 0 n
  have hm (j) := (W.slice_fibre h b hx (a j)).mp ((hh (a j)).mpr ⟨j,rfl⟩)
  choose p hp using fun j => (hm j).exists
  have htr : Transverse (W.equations γ τ X a b) := W.pull_transverse ht X
  refine ⟨p,fun j => (hp j).1,?_,fun j => (hp j).2,?_,?_,?_,htr.full,htr.triples⟩
  · intro j k hjk
    apply ha
    apply Option.some.inj
    rw [← (hp j).1,← (hp k).1,hjk]
  · intro y hy
    obtain ⟨i,hi,hl,hr⟩ := (W.world_fibre h.config b hx hy).2
    obtain ⟨j,rfl⟩ := (hh i).mp ⟨(h.live_iff i).mp hl,hr⟩
    exact ⟨j,(hm j).unique ⟨hi,hy⟩ (hp j)⟩
  · exact fun Y hne z hz he => hne (hu Y ⟨z,hz,he⟩)
  · exact fun j => W.conormal hf hc ‹∀ t, Ready (γ t)› hx htr j (hp j).1 (hp j).2

end Mount.Window
