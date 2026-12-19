import MotionPuncture
import FootPath

/-!
# Smooth terminal velocities at the moving feet

The two endpoint determinants have the same sign. Interpolate those
determinants smoothly, then correct the straight interpolation of the
velocities in just the moving normal direction. This gives the exact
two endpoint velocities and a nonsingular three-column frame. The
velocity is held fixed under small joint routing perturbations.
-/

noncomputable section
namespace SphereQ.Attachments
open Set Filter Topology Function Metric
open Tubes (J Feet)
open Sleeves (Frame columns)
open WallSwitch (nvec)
open TestSpheres (det orientation)
open Mount (e₁ e₂)
open scoped ContDiff Manifold

structure Approach (F : Movie) (K N : Kit) (a : Feet) (v : J → ℝ → Y) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (v i)
  start : ∀ i, v i 0 = K.velocity i
  finish : ∀ i, v i 1 = N.velocity i
  rank : ∀ t ∈ I, ∀ i, Injective (columns (v i t) (fderiv ℝ (F t ∘ a i t) 0))
  stable : ∀ᶠ B : Route.Param in 𝓝 0, ∀ t ∈ I, ∀ i,
    Injective (columns (v i t) (fderiv ℝ (GP.vary F B.1 t ∘ a i t) 0))

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → WallSwitch.Ambient}
  {a : Feet} {r : ℝ} {v : J → ℝ → Y}

theorem Aligned.pressure (h : Aligned f K g N) (hK : Valid u f K) (hN : Valid u g N)
    (hf : Imm f) (hg : Imm g) (i : J) :
    0 < Attachments.pressure f (K.foot i) 0 (K.velocity i) *
      Attachments.pressure g (N.foot i) 0 (N.velocity i) := by
  have hk := hK.truth hf i
  have hn := hN.truth hg i
  unfold Signed at hk hn
  rw [h.bits] at hk
  have hh := mul_pos hk hn
  apply (mul_pos_iff_of_pos_right (h.feet i)).mp
  have hs := (Mount.orient (Kit.bits g N i)).sq
  calc
    0 < _ := hh
    _ = (orientation (Kit.bits g N i))^2 *
        ((Attachments.pressure f (K.foot i) 0 (K.velocity i) *
          Attachments.pressure g (N.foot i) 0 (N.velocity i)) *
        (polar (K.foot i) 0 * polar (N.foot i) 0)) := by ring
    _ = _ := by rw [hs,one_mul]

theorem FootPath.rank_all (ha : FootPath K N a r) (hf : Imm f) (i : J) (t : ℝ) :
    Injective (fderiv ℝ (f ∘ a i t) 0) := by
  have hp : ‖(0:P)‖ ≤ r := by rw [norm_zero]; exact ha.positive.le
  rcases le_or_gt t 0 with hl|hl
  · rw [ha.before i t hl]
    exact ha.regular hf ⟨le_rfl,zero_le_one⟩ i hp
  rcases le_or_gt 1 t with hh|hh
  · rw [ha.after i t hh]
    exact ha.regular hf ⟨zero_le_one,le_rfl⟩ i hp
  exact ha.regular hf ⟨hl.le,hh.le⟩ i hp

theorem FootPath.target_smooth (ha : FootPath K N a r) (hf : Smooth F) (i : J) :
    ContDiff ℝ ∞ (uncurry (fun t => F t ∘ a i t)) := by
  have ht : ContMDiff 𝓘(ℝ,ℝ × P) 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ P) := contDiff_fst.contMDiff
  exact (ContMDiff.comp hf (ht.prodMk (ha.smooth i))).contDiff

theorem FootPath.vary_smooth (ha : FootPath K N a r) (hf : Smooth F) (i : J) :
    ContDiff ℝ ∞ (uncurry (fun z : Route.Param × ℝ => GP.vary F z.1.1 z.2 ∘ a i z.2)) := by
  have hh := ha.target_smooth hf i
  have hv : ContDiff ℝ ∞ (fun z : ℝ × P => GP.feature (a i z.1 z.2).val) :=
    (GP.feature_sphere.comp (ha.smooth i)).contDiff
  let U := (Route.Param × ℝ) × P
  let π : U → ℝ × P := fun z => (z.1.2,z.2)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.snd.prodMk contDiff_snd
  exact (hh.comp hπ).add ((GP.cutoff_smooth.comp contDiff_fst.snd).smul
    (contDiff_fst.fst.fst.clm_apply (hv.comp hπ)))

theorem FootPath.stable (ha : FootPath K N a r) (hf : Smooth F)
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hi : ∀ t ∈ I, ∀ i, Injective (columns (v i t) (fderiv ℝ (F t ∘ a i t) 0))) :
    ∀ᶠ B : Route.Param in 𝓝 0, ∀ t ∈ I, ∀ i,
      Injective (columns (v i t) (fderiv ℝ (GP.vary F B.1 t ∘ a i t) 0)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  apply eventually_all.mpr
  intro i
  have hd : ContDiff ℝ ∞ (fun z : Route.Param × ℝ =>
      fderiv ℝ (GP.vary F z.1.1 z.2 ∘ a i z.2) 0) :=
    (ha.vary_smooth hf i).fderiv contDiff_const (by simp)
  have hc := Sleeves.columns_smooth ((hv i).comp contDiff_snd) hd
  refine (hc.continuous.tendsto ((0 : Route.Param),t)).eventually_mem
    (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
  change Injective (columns (v i t) (fderiv ℝ (GP.vary F 0 t ∘ a i t) 0))
  rw [GP.vary_zero]
  exact hi t ht i

namespace Velocity

def A (F : Movie) (a : Feet) (i : J) (t : ℝ) : Frame := fderiv ℝ (F t ∘ a i t) 0

theorem derivative_smooth (ha : FootPath K N a r) (hf : Smooth F) (i : J) :
    ContDiff ℝ ∞ (A F a i) :=
  (ha.target_smooth hf i).fderiv contDiff_const (by simp)

theorem start (h : Chambers u f K g N F Q) (ha : FootPath K N a r) (i : J) :
    A F a i 0 = fderiv ℝ (f ∘ K.foot i) 0 := by
  have he : a i 0 =ᶠ[𝓝 (0:P)] K.foot i := by
    filter_upwards [closedBall_mem_nhds (0:P) ha.positive] with p hp
    exact ha.start i p (mem_closedBall_zero_iff.mp hp)
  rw [A,h.left]
  exact (he.fun_comp f).fderiv_eq

theorem finish (h : Chambers u f K g N F Q) (ha : FootPath K N a r) (i : J) :
    A F a i 1 = fderiv ℝ (g ∘ N.foot i) 0 := by
  have he : a i 1 =ᶠ[𝓝 (0:P)] N.foot i := by
    filter_upwards [closedBall_mem_nhds (0:P) ha.positive] with p hp
    exact ha.finish i p (mem_closedBall_zero_iff.mp hp)
  rw [A,h.right]
  exact (he.fun_comp g).fderiv_eq


/-- Correct only the normal component, keeping the two tangent
components of the proposed velocity. -/
def correct (B : Frame) (w : Y) (d : ℝ) : Y :=
  w + ((d - dot (nvec B) w) / dot (nvec B) (nvec B)) • nvec B

theorem unchanged (B : Frame) (w : Y) : correct B w (dot (nvec B) w) = w := by
  simp [correct]

theorem correct_dot (B : Frame) (hB : Injective B) (w : Y) (d : ℝ) :
    dot (nvec B) (correct B w d) = d := by
  have h : 0 < dot (nvec B) (nvec B) := WallSwitch.normal_pos hB
  have ha (x : ℝ) : dot (nvec B) (w+x • nvec B) =
      dot (nvec B) w + x * dot (nvec B) (nvec B) := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [correct,ha,div_mul_cancel₀ _ h.ne']
  ring

theorem normal_smooth {B : ℝ → Frame} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun t => nvec (B t)) := by
  have h1 := hB.clm_apply (contDiff_const (c := WallSwitch.vec (1,0)))
  have h2 := hB.clm_apply (contDiff_const (c := WallSwitch.vec (0,1)))
  unfold nvec WallSwitch.cross
  fun_prop

theorem correct_smooth {B : ℝ → Frame} {w : ℝ → Y} {d : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hi : ∀ t, Injective (B t))
    (hw : ContDiff ℝ ∞ w) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun t => correct (B t) (w t) (d t)) := by
  have hn := normal_smooth hB
  have h1 : ContDiff ℝ ∞ (fun t => dot (nvec (B t)) (w t)) := by unfold dot; fun_prop
  have h2 : ContDiff ℝ ∞ (fun t => dot (nvec (B t)) (nvec (B t))) := by unfold dot; fun_prop
  have h3 (t) : dot (nvec (B t)) (nvec (B t)) ≠ 0 := (WallSwitch.normal_pos (hi t)).ne'
  exact hw.add (((hd.sub h1).div h2 h3).smul hn)

theorem weighted_ne {d e : ℝ} (h : 0 < d*e) (t : ℝ) :
    (1-Real.smoothTransition t)*d + Real.smoothTransition t*e ≠ 0 := by
  have ht : Real.smoothTransition t ∈ I := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  rcases mul_pos_iff.mp h with ⟨hd,he⟩|⟨hd,he⟩
  · exact (MarkedProfile.mix_pos ht hd he).ne'
  have hp := MarkedProfile.mix_pos ht (neg_pos.mpr hd) (neg_pos.mpr he)
  unfold MarkedProfile.mix at hp
  linarith

theorem interpolate {B : ℝ → Frame} (hB : ContDiff ℝ ∞ B) (hi : ∀ t, Injective (B t))
    (v₀ v₁ : Y) (hs : 0 < dot (nvec (B 0)) v₀ * dot (nvec (B 1)) v₁) :
    ∃ w : ℝ → Y, ContDiff ℝ ∞ w ∧ w 0 = v₀ ∧ w 1 = v₁ ∧
      ∀ t, Injective (columns (w t) (B t)) := by
  let τ := Real.smoothTransition
  let v := fun t => (1-τ t) • v₀ + τ t • v₁
  let d := fun t => (1-τ t) * dot (nvec (B 0)) v₀ + τ t * dot (nvec (B 1)) v₁
  have ht : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  refine ⟨_,correct_smooth hB hi hv hd,?_,?_,?_⟩
  · simp [v,d,τ,Real.smoothTransition.zero,unchanged]
  · simp [v,d,τ,Real.smoothTransition.one,unchanged]
  intro t
  apply rank_of_dot (hi t) (w := nvec (B t)) (WallSwitch.normal_perp _)
  rw [correct_dot _ (hi t)]
  exact weighted_ne hs t

end Velocity

/-- Existence of a smooth nonsingular choice of terminal velocities,
jointly stable for a neighborhood of the zero routing parameter. -/
theorem moving_velocity (hK : Valid u f K) (hN : Valid u g N)
    (hal : Aligned f K g N) (h : Chambers u f K g N F Q) (ha : FootPath K N a r) :
    ∃ v : J → ℝ → Y, Approach F K N a v := by
  have hi (i : J) (t : ℝ) : Injective (Velocity.A F a i t) :=
    ha.rank_all (h.allowed.good t).imm i t
  have hf : Imm f := h.left ▸ (h.allowed.good 0).imm
  have hg : Imm g := h.right ▸ (h.allowed.good 1).imm
  have hs (i : J) : 0 < dot (nvec (Velocity.A F a i 0)) (K.velocity i) *
      dot (nvec (Velocity.A F a i 1)) (N.velocity i) := by
    rw [Velocity.start h ha,Velocity.finish h ha,dot_nvec,dot_nvec]
    exact hal.pressure hK hN hf hg i
  choose v hv h₀ h₁ hI using fun i => Velocity.interpolate
    (Velocity.derivative_smooth ha h.allowed.smooth i) (hi i) (K.velocity i) (N.velocity i) (hs i)
  exact ⟨v,hv,h₀,h₁,fun t _ i => hI i t,
    ha.stable h.allowed.smooth hv (fun t _ i => hI i t)⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.moving_velocity
#print axioms SphereQ.Attachments.FootPath.stable
