import TubeScale

/-!
# Differential rank through the flattened return

The local inverse in the source and the old immersion force each of the
two factors in the foot identity to have rank two. This removes any need
to assume rank of a full solid chart across a wide flat annulus.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J} {p : P} {x : S}

def Data.baseMap (D : Data F u L) (i : J) (t : ℝ) (p : P) :=
  D.tube i t (D.stop i,p)

theorem Data.base_smooth (D : Data F u L) (i : J) (t : ℝ) :
    ContDiff ℝ ∞ (D.baseMap i t) :=
  (D.tube_smooth i t).comp (f:=Prod.mk (D.stop i)) (contDiff_const.prodMk contDiff_id)

theorem two_factors {f : P → Y} {g : P → P} {h : P → Y} {p : P}
    (hg : ContDiffAt ℝ ∞ g p)
    (hh : ContDiffAt ℝ ∞ h (g p)) (hi : Injective (fderiv ℝ f p))
    (he : f =ᶠ[𝓝 p] h ∘ g) :
    Injective (fderiv ℝ g p) ∧ Injective (fderiv ℝ h (g p)) := by
  rw [he.fderiv_eq, fderiv_comp p (hh.differentiableAt (by simp))
    (hg.differentiableAt (by simp))] at hi
  have hj : Injective (fderiv ℝ g p) := fun _ _ e => hi (congrArg (fderiv ℝ h (g p)) e)
  have hs : Surjective (fderiv ℝ g p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ g p).toLinearMap)).mp hj
  refine ⟨hj,?_⟩
  intro v w h
  obtain ⟨v',rfl⟩ := hs v
  obtain ⟨w',rfl⟩ := hs w
  exact congrArg (fderiv ℝ g p) (hi h)

theorem Data.inverse_rank (D : Data F u L) (hf : Regular F)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i) (hx : D.foot i t p = x) :
    Injective (fderiv ℝ (D.baseMap i t) p) ∧
      ∃ β : ℝ × P → P, ContDiffAt ℝ ∞ β (t,ctr x) ∧ β (t,ctr x) = p ∧
       Injective (fderiv ℝ (fun v => β (t,v)) (ctr x)) ∧
       ∀ᶠ z in 𝓝 (t,ctr x), D.foot i z.1 (β z) = param x z.2 ∧ ‖β z‖ < D.rim i := by
  have h := D.inverse t ht i p hp
  unfold FootGerm at h
  rw [hx] at h
  obtain ⟨β,hβ,hb,hg⟩ := h
  have h0 : ‖β (t,ctr x)‖ < D.rim i := by rwa [hb]
  have h1 := hg.and (hβ.continuousAt.norm.eventually (gt_mem_nhds h0))
  have h2 : ContinuousAt (fun v => (t,v)) (ctr x) :=
    continuousAt_const.prodMk continuousAt_id
  let g := fun v => β (t,v)
  have h3 : ContDiffAt ℝ ∞ g (ctr x) :=
    hβ.comp _ (f:=Prod.mk t) (contDiffAt_const.prodMk contDiffAt_id)
  have h4 : F t ∘ param x =ᶠ[𝓝 (ctr x)] D.baseMap i t ∘ g := by
    filter_upwards [h2.eventually h1] with v hv
    exact (congrArg (F t) hv.1.symm).trans (D.base t ht i (g v) hv.2.le).symm
  have hi := (hf.chart t x).2
  have ha := two_factors h3
    (D.base_smooth i t).contDiffAt hi h4
  exact ⟨show Injective (fderiv ℝ (D.baseMap i t) p) by rw [← hb];exact ha.2,
    β,hβ,hb,ha.1,h1⟩

theorem Data.straight_rank (D : Data F u L) (ht : t ∈ Icc (0:ℝ) 1)
    {z : Section} (i : J) (hq : z.1 ∈ Ioo (-(L/10)) (L/10)) (hv : ‖z.2‖ < L/10) :
    Injective (fderiv ℝ (D.tube i t) z) := by
  have he : D.tube i t =ᶠ[𝓝 z] (D.ambient t).toWorld ∘ D.port i t := by
    have h₁ : ∀ᶠ z' in 𝓝 z, z'.1 ∈ Ioo (-(L/10)) (L/10) :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hq)
    have h₂ : ∀ᶠ z' in 𝓝 z, ‖z'.2‖ < L/10 :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hv)
    filter_upwards [h₁,h₂] with z' h1 h2
    exact D.straight t ht i z' h1 h2
  rw [he.fderiv_eq]
  have h : WallSwitch.Chart (D.port i t) :=
    WallSwitch.Chart.of_inverse (D.port i t).contDiff (D.port i t).symm.contDiff
      (D.port i t).left_inv
  exact ((D.ambient t).forward.comp h).rank z

namespace Safe
variable {D : Data F u L} (H : Safe D a W)

theorem early (hp : ‖p‖ ≤ D.rim i) (hq : (H.atSec i p).1 < L/10) :
    (H.atSec i p).1 ∈ Ioo (-(L/10)) (L/10) ∧ ‖(H.atSec i p).2‖ < L/10 := by
  have hlo := (H.section_bounds hp).1
  exact ⟨⟨by linarith [(shift_bound H.size.1 i).2,H.size.2,D.positive],hq⟩,
    (H.near_size hp hq.le).trans_lt (by linarith [H.size.2,D.positive])⟩

theorem arm_rank_thin (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i)
    (h2 : ‖p‖ ≤ D.join i + W i) :
    Injective (fderiv ℝ (D.tube i t) (H.atSec i p)) := by
  rcases lt_or_ge (H.atSec i p).1 (L/20) with hq|hq
  · obtain ⟨h1,h₂⟩ := H.early hp.le (by linarith [D.positive] : (H.atSec i p).1 < L/10)
    exact D.straight_rank ht i h1 h₂
  have hs := H.layout.sec_thin H.fit hp.le
    ((show a/20 ≤ L/20 by linarith [H.size.2]).trans hq) h2
  exact (H.ready.regular t ht i _ ⟨hq,(H.section_bounds hp.le).2⟩ _ hs).1

include H in
theorem arm_rank (hf : Regular F) (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i) :
    Injective (fderiv ℝ (D.arm t a W i) p) := by
  have hs : ContDiffAt ℝ ∞ (H.atSec i) p := H.layout.sec_smooth H.fit i hp.le
  have hr : Injective (fderiv ℝ (H.atSec i) p) := H.layout.sec_rank H.fit i hp.le
  rcases le_or_gt ‖p‖ (D.join i + W i) with h|h
  · have hh := WallSwitch.rank_comp hs (D.tube_smooth i t).contDiffAt hr (H.arm_rank_thin ht hp h)
    exact hh
  let g := fun q => (H.atSec i q).2
  let j := fun v : P => (D.stop i,v)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have he : H.atSec i =ᶠ[𝓝 p] j ∘ g := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
    exact Prod.ext (H.layout.sec_station_flat H.fit hq.le) rfl
  have hg : ContDiffAt ℝ ∞ g p := hs.snd
  rw [he.fderiv_eq,fderiv_comp p (hj.differentiable (by simp) _)
    (hg.differentiableAt (by simp))] at hr
  have hI : Injective (fderiv ℝ g p) := fun _ _ e => hr (congrArg (fderiv ℝ j (g p)) e)
  have hG : ‖g p‖ < D.rim i := H.layout.sec_radius H.fit hp
  have hB := (D.inverse_rank hf ht hG rfl).1
  have hh : D.arm t a W i =ᶠ[𝓝 p] D.baseMap i t ∘ g :=
    he.mono (fun _ hq => congrArg (D.tube i t) hq)
  rw [hh.fderiv_eq]
  exact WallSwitch.rank_comp hg (D.base_smooth i t).contDiffAt hI hB

end Safe
end SphereQ.Tubes
end
