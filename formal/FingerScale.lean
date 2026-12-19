import FingerCore

/-! # Producing admissible marked data at every sufficiently small scale -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff
namespace SphereQ.Finger
open Tubes (Section)

variable {u : U} {f : Map} {R a w r : ℝ}

theorem norm_small {z : Section} (hr : 0 < r)
    (h : z.1^2 + ‖z.2‖^2 < r^2) : ‖z‖ < r := by
  rw [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs];linarith [sq_nonneg ‖z.2‖]
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  linarith [sq_nonneg z.1]

theorem thin_subset (K : Shape) (hR : K.reserve < r) (hw : 2*K.width < r)
    (hr : K.rim < r) : K.solid ⊆ thickening r (spine K.stop) := by
  intro z hz
  apply Metric.mem_thickening_iff.mpr
  rcases hz with h|⟨ht,h⟩
  · refine ⟨0,⟨⟨le_rfl,K.stop_pos.le⟩,rfl⟩,?_⟩
    rw [dist_zero_right]
    exact (norm_small K.reserve_pos h).trans hR
  have hh : ‖z.2‖ < r := h.elim (fun h' => h'.trans_lt hw) (fun h' => h'.2.trans_lt hr)
  exact ⟨(z.1,0),⟨ht,rfl⟩,by simpa [Prod.dist_eq,dist_zero_right,hr,K.rpos.trans hr] using hh⟩

namespace Core
variable (K : Core u f)

def shape (hr : R ∈ Ioo 0 (K.stop/8)) (ha : a ∈ Ioo 0 R) (hw : w ∈ Ioc 0 (a/100)) :
    Shape where
  radius := a
  width := w
  stop := K.stop
  rim := 4*R
  elbow := 3*R
  reserve := R
  sizes := ⟨ha.1,hw.1,hw.2,by linarith [ha.2,hr.1],by linarith [ha.2,hw.2,hr.1,hr.2],
    by linarith [ha.2,hw.2,hr.1]⟩
  fits := ha.2
  long := by linarith [hr.2,hr.1]

theorem prepare (hu : IsOpen u) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ a ∈ Ioo 0 R, ∀ w ∈ Ioc 0 (a/100),
      ∃ B : Data u f, B.tube = K.tube ∧ B.foot = K.foot ∧ B.points = K.points ∧
        B.reserve = R ∧ B.radius = a ∧ B.width = w ∧ B.stop = K.stop ∧
        B.rim = 4*R ∧ B.elbow = 3*R ∧ Round B := by
  obtain ⟨δ,hδ,he,hc⟩ := K.thick hu
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp K.base
  obtain ⟨T,hT,hr⟩ := K.round
  obtain ⟨c,hc',ht⟩ := Metric.eventually_nhds_iff.mp hr
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos K.positive (by norm_num : (0:ℝ)<8))),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hδ (by norm_num : (0:ℝ)<4))),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hd (by norm_num : (0:ℝ)<4))),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc')] with R hR hd₁ hd₂ hd₃ hd₄
  change 0 < R at hR
  intro a ha w hw
  let B := K.shape (R:=R) (a:=a) (w:=w) ⟨hR,hd₁⟩ ha hw
  have hsub : B.solid ⊆ thickening δ (spine K.stop) :=
    thin_subset B (show R < δ by linarith)
      (show 2*w < δ by linarith [ha.2,hw.2]) (show 4*R < δ by linarith)
  have hbase (p : P) (hp : ‖p‖ ≤ B.rim) : K.tube (K.stop,p) = f (K.foot p) := by
    apply hb;rw [dist_zero_right]
    exact hp.trans_lt (show 4*R < d by linarith)
  have hfoot : InjOn K.foot (closedBall 0 B.rim) := by
    intro p hp q hq h
    have h₁ := mem_closedBall_zero_iff.mp hp
    have h₂ := mem_closedBall_zero_iff.mp hq
    have eq := he (hsub (B.ground h₁)) (hsub (B.ground h₂))
      ((hbase _ h₁).trans ((congrArg f h).trans (hbase _ h₂).symm))
    exact Prod.mk.inj eq |>.2
  refine ⟨{
    toShape := B
    good := K.good
    foot := K.foot
    smooth_foot := K.smooth_foot
    injective := hfoot
    tube := K.tube
    smooth := K.smooth
    rank := fun z hz => (hc _ (hsub hz)).1
    embedded := he.mono hsub
    inside := fun z hz => (hc _ (hsub hz)).2.1
    base := hbase
    points := K.points
    mark := K.mark
    clearance := ?_ },rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,T,hT,?_⟩
  · intro z hz hh
    exact (hc _ (hsub hz)).2.2 hh
  · intro z hz
    exact ht (show dist z 0 < c by
      rw [dist_zero_right]
      exact (norm_small hR hz).trans hd₄)

end Core
end SphereQ.Finger
end
#print axioms SphereQ.Finger.Core.prepare
