import ReadSlope

/-!
# The interior case of the mounted five-sphere test

The source carrying the omitted fifth sphere is tracked by its original
foot label. Its residual defines the wall near the exit. We use the
actual ascending path to connect the marked insertion to one centre
and the puncture to the other.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Insertion
open Attachments (polar pressure twist Side)
open Attachments.Pass (system)
open WallSwitch (Wall Ambient patch)
open TestSpheres (orientation Param Ready z up)
open Mount (Window air Signs study)

variable {u : U} {f : Map} {x y : S} {C : Ambient} {L : ℝ} {a X : Y}
  {t : ℝ} {q : Param} {b : Signs} {i : Fin 5} {W : Window f x u}

def testResidual (W : Window f x u) (q : Param) (i : Fin 5) (Z : Y) :=
  TestSpheres.residual q (W.localPoint Z) (z i)

theorem test_smooth (W : Window f x u) (q : Param) (i : Fin 5) :
    ContDiff ℝ ∞ (testResidual W q i) := by
  have hs : ContDiff ℝ ∞ (fun Z => TestSpheres.residual q Z (z i)) := by
    unfold TestSpheres.residual TestSpheres.sq
    fun_prop
  exact hs.comp W.local_chart.smooth

theorem test_zero (hf : Imm f) (hg : Imm (W.slice 0 5 q b)) (hq : Ready q)
    (hx : study X) (hy : W.slice 0 5 q b y = W.world X) (hl : W.label y = some i) :
    ∀ᶠ p in 𝓝 (0 : P), testResidual W q i (W.slice 0 5 q b (patch y p)) = 0 := by
  let G := W.slice 0 5 q b
  have ht : Tendsto (patch y) (𝓝 0) (𝓝 y) := by
    rw [Attachments.patch_eq_param]
    exact (param_smooth y).continuous.continuousAt.tendsto.mono_right
      (by rw [at_center])
  have ht' : Tendsto (W.localPoint ∘ G) (𝓝 y) (𝓝 X) := by
    have hc : Continuous (W.localPoint ∘ G) :=
      W.local_chart.smooth.continuous.comp hg.1.continuous
    have he : (W.localPoint ∘ G) y = X := by rw [comp_apply,show G y = _ from hy,W.local_world]
    simpa only [he] using hc.tendsto y
  filter_upwards [ht.eventually ((W.label_open hf i).eventually_mem hl),
    (ht'.comp ht).eventually (Mount.study_open.eventually_mem hx)] with p hp hs
  let Yₘ := W.localPoint (G (patch y p))
  have hh : G (patch y p) = W.world Yₘ := (W.world_local _).symm
  obtain ⟨j,hj,_,he⟩ := (W.world_fibre (Mount.ready_stage hq 0 5).config b hs hh).2
  have hji : j = i := Option.some.inj (hj.symm.trans hp)
  subst j
  exact he

theorem exit_sides (hf : Imm f) (hg : Imm (W.slice 0 5 q b)) (hq : Ready q)
    (hx : air X) (he : W.WallExit a q b i X t)
    (hy : W.slice 0 5 q b y = W.world (up X t))
    (H : Wall (W.slice 0 5 q b) y u C L) (s : Fin 3 → Bool) :
    let F := W.slice 0 5 q b
    let β := assign twist x b i
    JoinedIn (u \ range F) (W.world X) (system C y L s (!β)).center ∧
      JoinedIn (range F)ᶜ a (system C y L s β).center := by
  let F := W.slice 0 5 q b
  let β := assign twist x b i
  let R := W.radial i (up X t)
  let φ := testResidual W q i
  let γ := fun v => W.world (up X v)
  have hst : study (up X t) := by
    have h₀ := he.top
    exact ⟨(hx.upper t he.time.le (by linarith)).main,
      Mount.box_bound (abs_lt.mp hq.small_u).2.le hq.small_v.le he.hit⟩
  obtain ⟨hl,p,_,hp,hd⟩ := he.sign _ hy
  have hs : Side F (patch y) 0 (-R) β := transfer_radial W hg hp hd
  have hd' : DifferentiableAt ℝ φ (F y) :=
    (test_smooth W q i).differentiable (by simp) _
  have hr : 0 < fderiv ℝ φ (F y) R := by
    obtain ⟨m,hm,hm'⟩ := W.ray_exterior (hq.positive i) he.hit
    have h0 : F y = W.ray i (up X t) 0 := by
      simp [Mount.Window.ray,F,hy]
    have hh := hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (W.radial_derivative i (up X t)) h0
    exact hm.trans_eq (hh.unique hm').symm
  have hv : 0 < deriv (signedPosition C y β ∘ γ) t :=
    slope_sign H hg hs hd' (test_zero hf hg hq hst hy hl) hr he.smooth hy.symm he.transverse
  have hb (w : ℝ) (hw : w ∈ Ico (0 : ℝ) t) : γ w ∈ u \ range F :=
    ⟨he.inside w hw.1 (by linarith [hw.2,he.top]),he.before w hw.1 hw.2⟩
  have ha : ∀ᶠ w in 𝓝[>] t, JoinedIn (range F)ᶜ a (γ w) := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by linarith [he.top] : t < 3000-X.2.2))] with w hw hw'
    exact he.after w hw (by linarith)
  have h0 : W.world (up X 0) = W.world X := by simp [up]
  have hh := crossing_sides H he.smooth hy.symm he.time hv hb ha s
  rw [h0] at hh
  exact hh

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.exit_sides
