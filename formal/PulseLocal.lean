import PulsePerturb
import OrientationAtlas

/-!
# Uniform isolation along a straight interpolation

If the two imaginary parts vanish with the same invertible differential,
their straight interpolation has the same unique local zero, uniformly
in the interpolation parameter. Compactness is used after constructing
spacetime inverses that include the parameter.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology Metric
open scoped ContDiff Manifold

variable {q r : QuaternionPath} {c : S} {p : P} {t : ℝ} {z : Place}

def interpolate (F G : Chart → V) (w : ℝ × Chart) := (1-w.1) • F w.2 + w.1 • G w.2

theorem interpolation_regular {F G : Chart → V} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (interpolate F G) :=
  ((contDiff_const.sub contDiff_fst).smul (hF.comp contDiff_snd)).add
    (contDiff_fst.smul (hG.comp contDiff_snd))

theorem uniform_inverse {F G : Chart → V} {u : Chart}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hf : F u = 0) (hg : G u = 0)
    (hd : fderiv ℝ F u = fderiv ℝ G u) (hi : Injective (fderiv ℝ F u)) :
    ∀ᶠ w in 𝓝 u, ∀ s ∈ interval, (1-s) • F w + s • G w = 0 → w = u := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  let H := interpolate F G
  have h : ContDiff ℝ ∞ H := interpolation_regular hF hG
  have h0 := h.contDiffAt (x := (s,u))
  have hs := h0.hasStrictFDerivAt (by simp)
  have hin : Injective (fun v => fderiv ℝ H (s,u) (0,v)) := by
    have hc := hs.hasFDerivAt.comp u
      ((hasFDerivAt_const (𝕜 := ℝ) s u).prodMk (hasFDerivAt_id u))
    have hb := (((hF.differentiable (by simp) u).hasFDerivAt.const_smul (1-s)).add
      ((hG.differentiable (by simp) u).hasFDerivAt.const_smul s))
    rw [← hd,← add_smul,sub_add_cancel,one_smul] at hb
    have he := hc.unique hb
    intro v w hv
    apply hi
    rw [← he]
    exact hv
  obtain ⟨B,hB,hI⟩ := Routing.immersed_differential hs hin
  let J := fun w : ℝ × Chart => (w.1,H w)
  have hj : ContDiffAt ℝ ∞ J (s,u) := contDiffAt_fst.prodMk h0
  have hinj : Injective (fderiv ℝ J (s,u)) := hB.hasFDerivAt.fderiv.symm ▸ hI
  have dim : Module.finrank ℝ (ℝ × Chart) = Module.finrank ℝ (ℝ × V) := by
    simp [Module.finrank_prod,Chart,P,V]
  obtain ⟨A,hA⟩ := ChartMovie.Crossing.derivative_equiv hj hinj dim
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hj.toOpenPartialHomeomorph J hA hn
  have he : e.source ∈ 𝓝 (s,u) :=
    e.open_source.mem_nhds (hj.mem_toOpenPartialHomeomorph_source hA hn)
  have hx : Continuous (fun w : Chart × ℝ => (w.2,w.1)) := continuous_snd.prodMk continuous_fst
  have hy : Continuous (fun w : Chart × ℝ => (w.2,u)) := continuous_snd.prodMk continuous_const
  filter_upwards [(hx.tendsto (u,s)).eventually_mem he,(hy.tendsto (u,s)).eventually_mem he]
    with w h1 h2 hw
  have hzero : H (w.2,u) = 0 := by simp [H,interpolate,hf,hg]
  have heq : (w.2,w.1) = (w.2,u) := e.injOn h1 h2 (Prod.ext rfl (hw.trans hzero.symm))
  exact congrArg Prod.snd heq

def read (c : S) (y : Place) : Chart := (y.1,chartAt P c y.2)
def showAt (c : S) (y : Chart) : Place := (y.1,param c y.2)

theorem read_tends (he : param c p = z.2) : Tendsto (read c) (𝓝 z) (𝓝 (z.1,p)) := by
  have hin : z.2 ∈ (chartAt P c).source := he ▸ Attachments.param_mem c p
  have ht : ContinuousAt (read c) z :=
    continuousAt_fst.prodMk (((chartAt P c).continuousAt hin).comp (f := Prod.snd) continuousAt_snd)
  have hp : read c z = (z.1,p) := by rw [read,← he,Attachments.coord_param]
  simpa only [hp] using ht.tendsto

theorem show_read (he : param c p = z.2) :
    ∀ᶠ w in 𝓝 z, showAt c (read c w) = w := by
  have hin : z.2 ∈ (chartAt P c).source := he ▸ Attachments.param_mem c p
  filter_upwards [(continuous_snd.tendsto z).eventually_mem
    ((chartAt P c).open_source.mem_nhds hin)] with w hw
  exact Prod.ext rfl ((chartAt P c).left_inv hw)

theorem uniform_hit (hq : QuaternionLoop q) (hr : QuaternionLoop r)
    (he : param c p = z.2) (hf : im (q z.1 z.2) = 0) (hg : im (r z.1 z.2) = 0)
    (hd : fderiv ℝ (view q c) (z.1,p) = fderiv ℝ (view r c) (z.1,p))
    (hi : Injective (fderiv ℝ (view q c) (z.1,p))) :
    ∀ᶠ w in 𝓝 z, ∀ s ∈ interval,
      (1-s) • im (q w.1 w.2) + s • im (r w.1 w.2) = 0 → w = z := by
  have h1 : view q c (z.1,p) = 0 := by simp [view,he,hf]
  have h2 : view r c (z.1,p) = 0 := by simp [view,he,hg]
  have hu := uniform_inverse (view_smooth hq c) (view_smooth hr c) h1 h2 hd hi
  filter_upwards [(read_tends he).eventually hu,show_read he] with w hw hh s hs hh'
  have h3 : (1-s) • view q c (read c w) + s • view r c (read c w) = 0 := by
    change (1-s) • im (q (showAt c (read c w)).1 (showAt c (read c w)).2) +
      s • im (r (showAt c (read c w)).1 (showAt c (read c w)).2) = 0
    rwa [hh]
  exact hh.symm.trans (((congrArg (showAt c) (hw s hs h3))).trans (Prod.ext rfl he))

theorem Generic.finite (h : Generic q) : (hits q).Finite := by
  apply (compact_hits h.loop).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨c,p,he,hi⟩ := h.trans z hz
  have hu := uniform_hit h.loop h.loop he hz.2.2 hz.2.2 rfl hi
  obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp hu
  refine ⟨U,ho,Set.ext fun w => ?_⟩
  constructor
  · rintro ⟨hw,hq⟩
    exact hU hw _ ⟨le_rfl,zero_le_one⟩ (by simp [hq.2.2])
  · rintro rfl
    exact ⟨hm,hz⟩

end SphereQ.Loops.Pulse
