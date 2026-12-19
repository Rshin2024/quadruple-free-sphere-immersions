import TubeExterior
import TubeVary

/-!
# The regular movie on the actual fixed sphere

At an interior point use the inverse of the moving foot chart. At every
other point compactness of the smaller closed moving disks gives a
space-time neighborhood where the new movie agrees with the old one.
This proves smoothness also on the moving seams, without assuming a
smooth map from the sphere into the discontinuous set of patch labels.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L t : ℝ} {F : Movie} {u : U} {D : Data F u L} {x : S}

structure Schedule (D : Data F u L) where
  time : ℝ → ℝ
  size : ℝ → ℝ
  gauge : ℝ → Width
  time_smooth : ContDiff ℝ ∞ time
  size_smooth : ContDiff ℝ ∞ size
  width_smooth : ∀ i, ContDiff ℝ ∞ (fun t => gauge t i)
  time_mem : ∀ t, time t ∈ Icc (0:ℝ) 1
  valid : ∀ t, Safe D (size t) (gauge t)

namespace Schedule
variable (H : Schedule D)

def run : Movie := fun t => D.walk (H.time t) (H.size t) (H.gauge t)
def arm (i : J) := fun t => D.arm (H.time t) (H.size t) (H.gauge t) i

theorem arm_smooth (i : J) : ContDiff ℝ ∞ (uncurry (H.arm i)) :=
  varying_disk D H.time_smooth H.size_smooth H.width_smooth (fun t j => ((H.valid t).fit j).2) i

theorem equals_on_disk (t : ℝ) (i : J) {p : P} (hp : ‖p‖ ≤ D.rim i) :
    H.run t (D.foot i (H.time t) p) = H.arm i t p :=
  (H.valid t).whole (H.time_mem t) hp

theorem no_foot (h : D.tag (H.time t) x = none) (i : J) :
    ∀ᶠ z : ℝ × P in 𝓝 (t,ctr x), ∀ p : P, D.foot i (H.time z.1) p = param x z.2 →
      D.join i + 2*H.gauge z.1 i ≤ ‖p‖ := by
  have hb : D.join i + 2*H.gauge t i < D.rim i := ((H.valid t).fit i).2.rim
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hb
  let K := (Icc (0:ℝ) 1) ×ˢ closedBall (0:P) b
  let φ : ℝ × P → ℝ × S := fun z => (z.1,D.foot i z.1 z.2)
  have hc : IsClosed (φ '' K) :=
    ((isCompact_Icc.prod (isCompact_closedBall (0:P) b)).image
      (continuous_fst.prodMk (D.foot_cont i))).isClosed
  have hu : (H.time t,param x (ctr x)) ∈ (φ '' K)ᶜ := by
    rw [param_center]
    rintro ⟨⟨s,p⟩,hp,he⟩
    have hh : s = H.time t := congrArg Prod.fst he
    subst s
    exact D.none_tag h i p ((mem_closedBall_zero_iff.mp hp.2).trans_lt hb₂)
      (congrArg Prod.snd he)
  have ht : Continuous (fun z : ℝ × P => (H.time z.1,param x z.2)) :=
    (H.time_smooth.continuous.comp continuous_fst).prodMk
      ((param_smooth x).continuous.comp continuous_snd)
  have hw : Continuous (fun z : ℝ × P => D.join i + 2*H.gauge z.1 i) :=
    continuous_const.add (continuous_const.mul ((H.width_smooth i).continuous.comp continuous_fst))
  filter_upwards [(ht.continuousAt (x:=(t,ctr x))).eventually (hc.isOpen_compl.mem_nhds hu),
    (hw.continuousAt (x:=(t,ctr x))).eventually (gt_mem_nhds hb₁)] with z hz hw' p hp
  by_contra! h'
  exact hz ⟨(H.time z.1,p),⟨H.time_mem _,mem_closedBall_zero_iff.mpr (h'.trans hw').le⟩,
    Prod.ext rfl hp⟩

theorem exterior_germ (h : D.tag (H.time t) x = none) :
    ∀ᶠ z : ℝ × P in 𝓝 (t,ctr x), H.run z.1 (param x z.2) = F (H.time z.1) (param x z.2) := by
  have ha := eventually_all.mpr (H.no_foot h)
  filter_upwards [ha] with z hz
  cases he : D.tag (H.time z.1) (param x z.2) with
  | none => exact D.outside _ _ he
  | some r =>
    obtain ⟨i,p⟩ := r
    obtain ⟨hp,hp'⟩ := D.some_tag he
    rw [run,D.inside_disk _ _ he,
      (H.valid z.1).collar (H.time_mem z.1) hp.le (hz i p hp'), hp']

theorem interior_germ (hf : Regular F) {i : J} {p : P}
    (h : D.tag (H.time t) x = some (i,p)) :
    ∃ β : ℝ × P → P, ContDiffAt ℝ ∞ β (t,ctr x) ∧ β (t,ctr x) = p ∧
      Injective (fderiv ℝ (fun v => β (t,v)) (ctr x)) ∧
      ∀ᶠ z : ℝ × P in 𝓝 (t,ctr x), H.run z.1 (param x z.2) = H.arm i z.1 (β z) := by
  obtain ⟨hp,hx⟩ := D.some_tag h
  obtain ⟨_,β,hβ,h0,hi,he⟩ := D.inverse_rank hf (H.time_mem t) hp hx
  let ψ : ℝ × P → ℝ × P := fun z => (H.time z.1,z.2)
  have hψ : ContDiff ℝ ∞ ψ := (H.time_smooth.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨β ∘ ψ,hβ.comp (t,ctr x) (f:=ψ) hψ.contDiffAt,h0,hi,?_⟩
  filter_upwards [(hψ.continuous.continuousAt (x:=(t,ctr x))).eventually he] with z hz
  have eq : D.foot i (H.time z.1) (β (ψ z)) = param x z.2 := hz.1
  exact (congrArg (H.run z.1) eq.symm).trans (H.equals_on_disk z.1 i hz.2.le)

theorem regular (hf : Regular F) : Regular H.run := by
  apply regular_of_charts
  intro t x
  cases he : D.tag (H.time t) x with
  | none =>
    have h := H.exterior_germ he
    have ho := (hf.retime H.time_smooth).chart t x
    exact ChartMovie.Pasting.congr_regular (G:=fun s => F (H.time s) ∘ param x)
      (φ:=param x) h ho.1 ho.2
  | some z =>
    obtain ⟨i,p⟩ := z
    obtain ⟨β,hβ,h0,hi,hh⟩ := H.interior_germ hf he
    let g := fun t q => β (t,q)
    have hs : ContDiffAt ℝ ∞ (fun z : ℝ × P => H.arm i z.1 (β z)) (t,ctr x) :=
      (H.arm_smooth i).contDiffAt.comp (t,ctr x) (f:=fun z : ℝ × P => (z.1,β z))
        (contDiffAt_fst.prodMk hβ)
    have hd : ContDiffAt ℝ ∞ (g t) (ctr x) :=
      hβ.comp (ctr x) (f:=Prod.mk t) (contDiffAt_const.prodMk contDiffAt_id)
    have hm : ContDiff ℝ ∞ (H.arm i t) :=
      (H.arm_smooth i).comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id)
    have hr : Injective (fderiv ℝ (H.arm i t) (g t (ctr x))) := by
      change Injective (fderiv ℝ (H.arm i t) (β (t,ctr x)))
      rw [h0]
      exact (H.valid t).arm_rank hf (H.time_mem t) (D.some_tag he).1
    exact ChartMovie.Pasting.congr_regular (G:=fun s => H.arm i s ∘ g s)
      (φ:=param x) hh hs (WallSwitch.rank_comp hd hm.contDiffAt hi hr)

theorem allowed (hf : Allowed u F) : Allowed u H.run := by
  have hr := H.regular hf.regular
  exact ⟨hr.1,fun t => ⟨hr.2 t,(H.valid t).free (H.time_mem t) (hf.good _).free,
    (H.valid t).walk_inside (H.time_mem t) (hf.good _).inside⟩⟩

end Schedule
end SphereQ.Tubes
end
