import SwitchPaste

/-!
# Actual quadruple-free regular homotopy of an immersed sphere

The only geometric point hypothesis is a singleton fibre of the original
immersion. For every sufficiently small scale the same ambient chart
works for all sign choices and all admissible positive widths.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch

open SphereQ (S U Map Imm param ctr)
open ChartMovie (widthOK)
open scoped Manifold
variable {L η t : ℝ} {x y : S} {f : Map} {C : Ambient} {u : U} {X : Pt}
    {p : Plane} {k : Signs}

def readPlane (f : Map) (C : Ambient) (y : S) := code f C ∘ param y

theorem read_smooth (hf : Imm f) (C : Ambient) (y : S) :
    ContDiff ℝ ∞ (readPlane f C y) :=
  transverse.contDiff.comp (C.inverse_smooth.comp ((hf.1.comp (SphereQ.param_smooth y)).contDiff))

theorem dist_cont (s : ℝ) : Continuous (distSq s) := by unfold distSq; fun_prop

theorem old_cont (hf : Imm f) (C : Ambient) (y : S) :
    Continuous (fun v => distSq 0 (coords f C (param y v))) :=
  (dist_cont _).comp (C.inverse_smooth.continuous.comp
    (hf.1.continuous.comp (SphereQ.param_smooth y).continuous))

theorem Wall.read_rank (H : Wall f x u C L) (hf : Imm f)
    (hy : distSq 0 (coords f C y) < (16*L)^2) :
    Function.Injective (fderiv ℝ (readPlane f C y) (ctr y)) := by
  have h1 : distSq 0 (coords f C (param y (ctr y))) < (20*L)^2 := by
    rw [SphereQ.param_center]
    nlinarith
  have h2 : f ∘ param y =ᶠ[𝓝 (ctr y)] (C.toWorld ∘ ⇑wall) ∘ readPlane f C y := by
    filter_upwards [(old_cont hf C y).continuousAt.eventually (gt_mem_nhds h1)] with v hv
    exact H.old hv.le
  have hi : Function.Injective (fderiv ℝ (f ∘ param y) (ctr y)) :=
    (SphereQ.inj_iff f y (hf.1 y)).mp (hf.2 y)
  have hw := C.smooth.comp wall.contDiff
  rw [h2.fderiv_eq, fderiv_comp _ (hw.differentiable (by simp) _)
    ((read_smooth hf C y).differentiable (by simp) _)] at hi
  intro v w h
  exact hi (congrArg (fderiv ℝ (C.toWorld ∘ ⇑wall) (readPlane f C y (ctr y))) h)

variable (D : Family L)

theorem Wall.regular (H : Wall f x u C L) (he : widthOK L η) (hk : Good k) (hf : Imm f) :
    SphereQ.Regular (sphereMovie f C D η k) := by
  apply SphereQ.regular_of_charts
  intro t y
  let r := readPlane f C y
  have hq := old_cont hf C y
  rcases lt_or_ge (distSq 0 (coords f C y)) ((16*L)^2) with hy|hy
  · have h1 : distSq 0 (coords f C (param y (ctr y))) < (16*L)^2 := by
      rwa [SphereQ.param_center]
    have h2 : ∀ᶠ p in 𝓝 (ctr y), ∀ t, sphereMovie f C D η k t (param y p) =
        C.toWorld (movie D η k t (r p)) := by
      filter_upwards [hq.continuousAt.eventually (gt_mem_nhds h1)] with p hp t'
      exact if_pos hp
    have hr := read_smooth hf C y
    have hM := smooth D he hk
    constructor
    · have hs : ContDiff ℝ ∞ (fun z : ℝ × Plane => C.toWorld (movie D η k z.1 (r z.2))) :=
        C.smooth.comp (hM.comp (contDiff_fst.prodMk (hr.comp contDiff_snd)))
      apply (hs.contDiffAt (x:=(t,ctr y))).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.continuousAt (x:=(t,ctr y))).eventually h2] with z hz
      exact hz _
    · have hh : sphereMovie f C D η k t ∘ param y =ᶠ[𝓝 (ctr y)]
          C.toWorld ∘ movie D η k t ∘ r := h2.mono (fun _ h => h t)
      rw [hh.fderiv_eq]
      have ht : ContDiff ℝ ∞ (movie D η k t) :=
        hM.comp (f:=fun v => (t,v)) (contDiff_const.prodMk contDiff_id)
      exact rank_comp (ht.comp hr).contDiffAt C.smooth.contDiffAt
        (rank_comp hr.contDiffAt ht.contDiffAt (H.read_rank hf hy) (rank D he hk _ _))
        (C.forward.rank _)
  have h1 : (8*L)^2 < distSq 0 (coords f C (param y (ctr y))) := by
    rw [SphereQ.param_center]
    nlinarith [sq_pos_of_pos H.positive]
  have h2 : ∀ᶠ p in 𝓝 (ctr y), ∀ t, sphereMovie f C D η k t (param y p) = f (param y p) := by
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds h1)] with p hp t'
    exact H.outside D η k t' hp.le
  constructor
  · have hs : ContDiff ℝ ∞ (fun z : ℝ × Plane => f (param y z.2)) :=
      (hf.1.comp (SphereQ.param_smooth y)).contDiff.comp contDiff_snd
    apply (hs.contDiffAt (x:=(t,ctr y))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x:=(t,ctr y))).eventually h2] with z hz
    exact hz _
  · have hh : sphereMovie f C D η k t ∘ param y =ᶠ[𝓝 (ctr y)] f ∘ param y :=
      h2.mono (fun _ h => h t)
    rw [hh.fderiv_eq]
    exact (SphereQ.inj_iff f y (hf.1 y)).mp (hf.2 y)

theorem Wall.allowed (H : Wall f x u C L) (he : widthOK L η) (hk : Good k) (hf : SphereQ.Good u f) :
    SphereQ.Allowed u (sphereMovie f C D η k) := by
  have hr := H.regular D he hk hf.imm
  exact ⟨hr.1,fun t => ⟨hr.2 t,H.free D he hk hf.free t,H.new_inside D he hk hf.inside t⟩⟩

def attachment (f : Map) (C : Ambient) (D : Family L) (η : ℝ) (k : Signs) (e : ℝ) :=
  graft f C L (joined D η k (e*L) 1)

theorem Wall.passage (H : Wall f x u C L) (he : widthOK L η) (hk : Good k) (hf : SphereQ.Good u f) :
    SphereQ.Joined u (attachment f C D η k 1) (attachment f C D η k (-1)) := by
  have h := SphereQ.Joined.of_times (H.allowed D he hk hf) (-2) 3
  unfold sphereMovie at h
  rw [start_map D η k le_rfl,end_map D η k le_rfl] at h
  simpa only [attachment,one_mul,neg_one_mul] using h

theorem switch_on_sphere (hf : SphereQ.Good u f) (hx : ∀ y, f y = f x → y = x)
    (hu : u ∈ 𝓝 (f x)) :
    ∃ C : Ambient, ∃ r > (0:ℝ), ∀ L ∈ Ioo (0:ℝ) r, ∃ H : Wall f x u C L,
      ∀ η, ∀ he : widthOK L η, ∀ k : Signs, Good k →
        SphereQ.Joined u (attachment f C (bundle H.positive he) η k 1)
          (attachment f C (bundle H.positive he) η k (-1)) := by
  obtain ⟨C,r,hr,h⟩ := wall_exists hf.imm hx hu
  exact ⟨C,r,hr,fun L hL => ⟨h L hL,fun _ he _ hk =>
    (h L hL).passage (bundle (h L hL).positive he) he hk hf⟩⟩

end WallSwitch
end
