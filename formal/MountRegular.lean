import MountSphere

/-!
# Smoothness and rank on the old connected sphere

All radii and extension weights may vary simultaneously. A fixed
open collar separates the inner construction from the old immersion,
so the joint smoothness statement includes every seam.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks
open WallSwitch (Chart vec distSq Ambient coords readPlane)
open TestSpheres (Pt Param)
open SphereQ (S Map U param ctr)
open scoped ContDiff Manifold

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)
  {R s : ℝ → Values} {q : ℝ → Param}

def family (R s : ℝ → Values) (b : Signs) : SphereQ.Movie :=
  fun t => W.mounted (R t) (s t) b

theorem board_smooth (hR : ∀ i, ContDiff ℝ ∞ (fun t => R t i))
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => s t i)) (b : Signs) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => W.board (R z.1) (s z.1) b z.2) := by
  have h := assembly_smooth hR hs (polarities W.side b)
  exact W.encode_smooth.comp
    (h.comp (f := fun z : ℝ × Plane => (z.1,W.scale⁻¹ • z.2)) (by fun_prop))

theorem board_rank {R s : Values} (h : Valid R s) (b : Signs) (p : Plane) :
    Function.Injective (fderiv ℝ (W.board R s b) p) := by
  have hsc : Chart (fun p : Plane => W.scale⁻¹ • p) :=
    Chart.of_inverse (r := fun p : Plane => W.scale • p) (by fun_prop) (by fun_prop)
      (smul_inv_smul₀ W.scale_ne)
  have ha : ContDiff ℝ ∞ (assembly R s (polarities W.side b)) := by
    have h' := assembly_smooth (R := fun _ => R) (s := fun _ => s)
      (fun _ => contDiff_const) (fun _ => contDiff_const) (polarities W.side b)
    exact h'.comp (f := fun p => ((0:ℝ),p)) (contDiff_const.prodMk contDiff_id)
  have hr := WallSwitch.rank_comp hsc.smooth.contDiffAt ha.contDiffAt
    (hsc.rank p) (h.rank (polarities W.side b) _)
  exact WallSwitch.rank_comp (ha.comp hsc.smooth).contDiffAt W.encode_smooth.contDiffAt
    hr (W.encode_chart.rank _)

theorem regular (hf : SphereQ.Imm f)
    (hR : ∀ i, ContDiff ℝ ∞ (fun t => R t i)) (hs : ∀ i, ContDiff ℝ ∞ (fun t => s t i))
    (h : ∀ t, Valid (R t) (s t)) (b : Signs) : SphereQ.Regular (W.family R s b) := by
  apply SphereQ.regular_of_charts
  intro t y
  let r := readPlane f W.C y
  have hq := WallSwitch.old_cont hf W.C y
  rcases lt_or_ge (distSq 0 (coords f W.C y)) ((16*W.L)^2) with hy|hy
  · have h1 : distSq 0 (coords f W.C (param y (ctr y))) < (16*W.L)^2 := by
      rwa [SphereQ.param_center]
    have h2 : ∀ᶠ p in 𝓝 (ctr y), ∀ t, W.family R s b t (param y p) =
        W.C.toWorld (W.board (R t) (s t) b (r p)) := by
      filter_upwards [hq.continuousAt.eventually (gt_mem_nhds h1)] with p hp t'
      exact if_pos hp
    have hr := WallSwitch.read_smooth hf W.C y
    have hM := W.board_smooth hR hs b
    constructor
    · have hc : ContDiff ℝ ∞ (fun z : ℝ × Plane =>
          W.C.toWorld (W.board (R z.1) (s z.1) b (r z.2))) :=
        W.C.smooth.comp (f := fun z : ℝ × Plane => W.board (R z.1) (s z.1) b (r z.2))
          (hM.comp (f := fun z : ℝ × Plane => (z.1,r z.2))
            (contDiff_fst.prodMk (hr.comp contDiff_snd)))
      apply (hc.contDiffAt (x := (t,ctr y))).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.continuousAt (x := (t,ctr y))).eventually h2] with z hz
      exact hz _
    · have hh : W.family R s b t ∘ param y =ᶠ[𝓝 (ctr y)]
          W.C.toWorld ∘ W.board (R t) (s t) b ∘ r := h2.mono (fun _ he => he t)
      rw [hh.fderiv_eq]
      have ht : ContDiff ℝ ∞ (W.board (R t) (s t) b) :=
        hM.comp (f := fun v => (t,v)) (contDiff_const.prodMk contDiff_id)
      exact WallSwitch.rank_comp (ht.comp hr).contDiffAt W.C.smooth.contDiffAt
        (WallSwitch.rank_comp hr.contDiffAt ht.contDiffAt
          (W.wall.read_rank hf hy) (W.board_rank (h t) b _)) (W.C.forward.rank _)
  have h1 : (8*W.L)^2 < distSq 0 (coords f W.C (param y (ctr y))) := by
    rw [SphereQ.param_center]
    nlinarith [sq_pos_of_pos W.pos]
  have h2 : ∀ᶠ p in 𝓝 (ctr y), ∀ t, W.family R s b t (param y p) = f (param y p) := by
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds h1)] with p hp t'
    exact W.outside _ _ b hp.le
  constructor
  · have hc : ContDiff ℝ ∞ (fun z : ℝ × Plane => f (param y z.2)) :=
      (hf.1.comp (SphereQ.param_smooth y)).contDiff.comp contDiff_snd
    apply (hc.contDiffAt (x := (t,ctr y))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x := (t,ctr y))).eventually h2] with z hz
    exact hz _
  · have hh : W.family R s b t ∘ param y =ᶠ[𝓝 (ctr y)] f ∘ param y :=
      h2.mono (fun _ he => he t)
    rw [hh.fderiv_eq]
    exact (SphereQ.inj_iff f y (hf.1 y)).mp (hf.2 y)

theorem allowed (hf : SphereQ.Good u f)
    (hR : ∀ i, ContDiff ℝ ∞ (fun t => R t i)) (hs : ∀ i, ContDiff ℝ ∞ (fun t => s t i))
    (h : ∀ t, Config (q t) (R t) (s t)) (b : Signs) (he : ∀ t X, ¬fourEvent (q t) (R t) (s t) X) :
    SphereQ.Allowed u (W.family R s b) := by
  have hr := W.regular hf.imm hR hs (fun t => (h t).valid) b
  exact ⟨hr.1,fun t => ⟨hr.2 t,W.free hf.free (h t) b (he t),
    W.inside (h t).valid hf.inside b⟩⟩

theorem negative_allowed (hf : SphereQ.Good u f)
    (hR : ∀ i, ContDiff ℝ ∞ (fun t => R t i)) (hs : ∀ i, ContDiff ℝ ∞ (fun t => s t i))
    (h : ∀ t, Config (q t) (R t) (s t)) (b : Signs)
    (hv : ∀ t, (q t).2 = 0) (hu : ∀ t, (q t).1 < 0) : SphereQ.Allowed u (W.family R s b) :=
  W.allowed hf hR hs h b (fun t => cubic_free (hv t) (hu t))

end Window
end Mount
