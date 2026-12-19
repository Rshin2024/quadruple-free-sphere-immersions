import SwitchNormal
import SmoothSpace

/-!
# A straightened wall exists on every singly covered patch

The source is the actual unit sphere. At any point with singleton fibre,
the immersion supplies the rank and germ data for SwitchNormal. Compactness
of the sphere excludes all other sheets in a uniform small target ball.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open SphereQ (S U Map Imm Good param ctr)
open scoped Manifold

variable {L : ℝ} {x : S} {f : Map} {C : Ambient} {u : U} {X : Pt}

def patch (x : S) (p : Plane) := param x (p + ctr x)
def localCoord (x y : S) := chartAt Plane x y - ctr x
def branch (f : Map) (x : S) := f ∘ patch x

@[simp] theorem patch_zero (x : S) : patch x 0 = x := by simp [patch]

@[simp] theorem coord_patch (x : S) (p : Plane) : localCoord x (patch x p) = p := by
  have h : p + ctr x ∈ (chartAt Plane x).target := by
    rw [SphereQ.param_target]; exact mem_univ _
  rw [localCoord,patch,(chartAt Plane x).right_inv h,add_sub_cancel_right]

@[simp] theorem coord_self (x : S) : localCoord x x = 0 := sub_self _

theorem patch_injective (x : S) : Function.Injective (patch x) :=
  Function.LeftInverse.injective (g:=localCoord x) (coord_patch x)

theorem local_patch (x : S) : ∀ᶠ y in 𝓝 x, patch x (localCoord x y) = y := by
  filter_upwards [(chartAt Plane x).open_source.mem_nhds (mem_chart_source Plane x)] with y hy
  rw [patch,localCoord,sub_add_cancel]
  exact (chartAt Plane x).left_inv hy

theorem local_tends (x : S) : Tendsto (localCoord x) (𝓝 x) (𝓝 0) := by
  have hc : ContinuousAt (localCoord x) x :=
    ((chartAt Plane x).continuousAt (mem_chart_source Plane x)).sub continuousAt_const
  simpa only [coord_self] using hc.tendsto

theorem branch_smooth (hf : Imm f) (x : S) : ContDiff ℝ ∞ (branch f x) := by
  have h : ContDiff ℝ ∞ (f ∘ param x) := (hf.1.comp (SphereQ.param_smooth x)).contDiff
  exact h.comp (translate_chart (ctr x)).smooth

theorem branch_rank (hf : Imm f) (x : S) :
    Function.Injective (fderiv ℝ (branch f x) 0) := by
  have hi := (SphereQ.inj_iff f x (hf.1 x)).mp (hf.2 x)
  have hs := SphereQ.stereo_deriv hf.1 x
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt (fun p : Plane => p + ctr x)
      (ContinuousLinearMap.id ℝ Plane) 0 := (hasFDerivAt_id (0 : Plane)).add_const (ctr x)
  have h : HasFDerivAt (f ∘ param x) (fderiv ℝ (f ∘ param x) (ctr x)) (0+ctr x) := by
    rw [zero_add]; exact hd
  have h' := (h.comp 0 hg).fderiv
  change Function.Injective (fderiv ℝ ((f ∘ param x) ∘ (fun p => p + ctr x)) 0)
  rw [h']
  exact hi

theorem agrees_center (h : Agrees C (branch f x)) : C.toWorld 0 = f x := by
  have he := h.self_of_nhds
  simpa [branch] using he

theorem agrees_wall (h : Agrees C (branch f x)) :
    ∀ᶠ p in 𝓝 (0:Plane), C.toWorld (wall p) = f (patch x p) := by
  have ht : Tendsto (⇑wall) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using wall.continuous.tendsto 0
  filter_upwards [ht.eventually h] with p hp
  have h0 : (wall p).1 = 0 := rfl
  simpa only [transverse_wall,h0,zero_smul,add_zero,branch,Function.comp_apply] using hp

theorem single_isolated (hf : Continuous f) (hc : C.toWorld 0 = f x)
    (hx : ∀ y, f y = f x → y = x) {P : S → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ X in 𝓝 (0:Pt), ∀ y, f y = C.toWorld X → P y := by
  obtain ⟨W,hW,ho,hxW⟩ := _root_.mem_nhds_iff.mp hp
  have hK : IsClosed (f '' Wᶜ) := (ho.isClosed_compl.isCompact.image hf).isClosed
  have h0 : C.toWorld 0 ∈ (f '' Wᶜ)ᶜ := by
    rintro ⟨y,hy,he⟩
    exact hy ((hx y (he.trans hc)).symm ▸ hxW)
  filter_upwards [(C.smooth.continuous.continuousAt (x:=0)).eventually
    (hK.isOpen_compl.mem_nhds h0)] with X hX y he
  apply hW
  by_contra hy
  exact hX ⟨y,hy,he⟩

/-- Local coordinates and exact fibres of the old immersion. The larger
radius 20L is used only to provide an open buffer for the cut at 16L. -/
structure Wall (f : Map) (x : S) (u : U) (C : Ambient) (L : ℝ) : Prop where
  positive : 0 < L
  center : C.toWorld 0 = f x
  frame : ∀ X, distSq 0 X ≤ (20*L)^2 →
    C.toWorld X = f (patch x (transverse X)) + X.1 • normal (branch f x) 0
  unique : ∀ X, distSq 0 X ≤ (20*L)^2 → ∀ y, f y = C.toWorld X →
    X.1 = 0 ∧ y = patch x (transverse X)
  inside : ∀ X, distSq 0 X ≤ (20*L)^2 → C.toWorld X ∈ u

theorem norm_bound {r : ℝ} (hr : 0 < r) (hX : distSq 0 X ≤ r^2) : ‖X‖ ≤ r := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [distSq,sub_zero] at hX
  exact max_le (abs_le_of_sq_le_sq (by linarith [sq_nonneg X.2.1,sq_nonneg X.2.2]) hr.le)
    (max_le (abs_le_of_sq_le_sq (by linarith [sq_nonneg X.1,sq_nonneg X.2.2]) hr.le)
      (abs_le_of_sq_le_sq (by linarith [sq_nonneg X.1,sq_nonneg X.2.1]) hr.le))

theorem wall_exists (hf : Imm f) (hx : ∀ y, f y = f x → y = x) (hu : u ∈ 𝓝 (f x)) :
    ∃ C : Ambient, ∃ r > (0:ℝ), ∀ L ∈ Ioo (0:ℝ) r, Wall f x u C L := by
  obtain ⟨C,hC⟩ := ambient_exists (branch_smooth hf x) (branch_rank hf x)
  have hc := agrees_center hC
  have hh : ∀ᶠ y in 𝓝 x, C.toWorld (wall (localCoord x y)) = f y ∧
      patch x (localCoord x y) = y := by
    filter_upwards [(local_tends x).eventually (agrees_wall hC),local_patch x] with y h1 h2
    exact ⟨h1.trans (congrArg f h2),h2⟩
  have hP : ∀ᶠ X in 𝓝 (0:Pt), ∀ y, f y = C.toWorld X →
      X.1 = 0 ∧ y = patch x (transverse X) := by
    filter_upwards [single_isolated hf.1.continuous hc hx hh] with X hX y hy
    obtain ⟨h1,h2⟩ := hX y hy
    have he := C.forward.inj (h1.trans hy)
    rw [← he,transverse_wall]
    exact ⟨rfl,h2.symm⟩
  have hU : ∀ᶠ X in 𝓝 (0:Pt), C.toWorld X ∈ u := by
    apply (C.smooth.continuous.continuousAt (x:=0)).eventually
    rwa [hc]
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hC.and (hP.and hU))
  refine ⟨C,d/20,by positivity,fun L hL => ?_⟩
  have hb {X : Pt} (h : distSq 0 X ≤ (20*L)^2) : X ∈ ball (0:Pt) d := by
    rw [mem_ball_zero_iff]
    exact (norm_bound (by linarith [hL.1]) h).trans_lt (by linarith [hL.2])
  exact ⟨hL.1,hc,fun _ h => (hd' (hb h)).1,fun _ h => (hd' (hb h)).2.1,
    fun _ h => (hd' (hb h)).2.2⟩

end WallSwitch
end
