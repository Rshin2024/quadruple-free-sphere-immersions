import FingerFilm
import PlacementInverse

/-!
# Pasting at one fixed attachment disk

The base identity and the rank of the solid chart give the local
coordinates on the source. The smaller closed disk containing all
changes also gives a fixed exterior germ along the seam.
-/
noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Finger
open Tubes (Section)

variable {u : U} {f : Map}

namespace Data
variable (K : Data u f)

theorem outside (A : Disk) (x : S) (hx : ¬ ∃ p, K.uses x p) :
    K.plug A x = f x := by
  classical
  rw [plug,dif_neg hx]

theorem on_foot (A : Disk) (p : P) (hp : ‖p‖ < K.rim) :
    K.plug A (K.foot p) = K.tube (A p) := by
  classical
  have hx : ∃ q, K.uses (K.foot p) q := ⟨p,hp,rfl⟩
  rw [plug,dif_pos hx]
  have he : hx.choose = p := K.injective
    (mem_closedBall_zero_iff.mpr hx.choose_spec.1.le)
    (mem_closedBall_zero_iff.mpr hp.le) hx.choose_spec.2
  rw [he]

theorem flat : K.plug (fun p => (K.stop,p)) = f := by
  funext x
  by_cases h : ∃ p, K.uses x p
  · obtain ⟨p,hp,rfl⟩ := h
    rw [K.on_foot _ p hp,K.base p hp.le]
  exact K.outside _ _ h

theorem zero_mem : ‖(0:P)‖ < K.rim := by simpa using K.toShape.rpos

theorem no_center (p : P) (hp : ‖p‖ ≤ K.rim) :
    f (K.foot p) ≠ K.tube 0 := by
  rw [← K.base p hp]
  intro he
  have h := K.embedded (K.toShape.ground hp) K.toShape.center he
  exact K.toShape.stop_pos.ne' (congrArg Prod.fst h)

theorem points_outside (i : Fin 3) : ¬ ∃ p, K.uses (K.points i) p := by
  rintro ⟨p,hp,he⟩
  exact K.no_center p hp.le ((congrArg f he).trans (K.mark.value i))

theorem base_rank {p : P} (hp : ‖p‖ < K.rim) :
    Injective (fderiv ℝ (f ∘ K.foot) p) := by
  have he : f ∘ K.foot =ᶠ[𝓝 p] K.tube ∘ (Prod.mk K.stop) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact (K.base q hq.le).symm
  have hd : HasFDerivAt (Prod.mk K.stop : P → Section) (ContinuousLinearMap.inr ℝ ℝ P) p :=
    (hasFDerivAt_const K.stop p).prodMk (hasFDerivAt_id p)
  rw [he.fderiv_eq,((K.smooth.differentiable (by simp) _).hasFDerivAt.comp p hd).fderiv]
  exact (K.rank _ (K.toShape.ground hp.le)).comp fun _ _ hv => congrArg Prod.snd hv

/-- The inverse coordinates are in the static chart based at the
physical source point of the chosen foot parameter. -/
theorem inverse_foot {p : P} (hp : ‖p‖ < K.rim) :
    ∃ β : P → P, ContDiffAt ℝ ∞ β 0 ∧ β 0 = p ∧ Injective (fderiv ℝ β 0) ∧
      ∀ᶠ v in 𝓝 (0:P), K.foot (β v) = param (K.foot p) v ∧ ‖β v‖ < K.rim := by
  let a : Tubes.Feet := fun _ _ => K.foot
  have hs : ContMDiff 𝓘(ℝ,ℝ × P) (𝓡 2) ∞ (uncurry (a 0)) :=
    K.smooth_foot.comp contDiff_snd.contMDiff
  have h := Attachments.moving_germ (a:=a) (i:=0) (t:=0) hs K.good.imm (K.base_rank hp)
  obtain ⟨γ,hγ,h₀,hg⟩ := h
  let x := K.foot p
  have he : ctr (a 0 0 p) = 0 := center_zero _
  rw [he] at hγ h₀ hg
  let β := γ ∘ Prod.mk 0
  have hβ : ContDiffAt ℝ ∞ β 0 :=
    hγ.comp 0 (f:=Prod.mk 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hh : ∀ᶠ v in 𝓝 (0:P), K.foot (β v) = param x v ∧ ‖β v‖ < K.rim := by
    have ht : Tendsto (Prod.mk (0:ℝ) : P → ℝ × P) (𝓝 0) (𝓝 (0,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have hb : ‖β 0‖ < K.rim := by change ‖γ _‖ < _; rwa [h₀]
    exact (ht.eventually hg).and (hβ.continuousAt.norm.eventually (gt_mem_nhds hb))
  have hq : f ∘ param x =ᶠ[𝓝 0] (f ∘ K.foot) ∘ β :=
    hh.mono fun _ hv => congrArg f hv.1.symm
  have hi := (inj_iff f x (K.good.imm.1 x)).mp (K.good.imm.2 x)
  change Injective (fderiv ℝ (f ∘ param x) (ctr x)) at hi
  rw [center_zero] at hi
  have hr := Tubes.two_factors hβ
    ((K.good.imm.1.comp K.smooth_foot).contDiff.contDiffAt) hi hq
  exact ⟨β,hβ,h₀,hr.1,hh⟩

end Data

namespace FilmOn
variable {A : Film} (K : Data u f) (h : FilmOn K.toShape A)

include h

theorem outside_germ {x : S} (hx : ¬ ∃ p, K.uses x p) :
    ∀ᶠ y in 𝓝 x, ∀ t, K.play A t y = f y := by
  obtain ⟨b,hb,hc⟩ := h.collar
  let C := K.foot '' closedBall (0:P) b
  have hs : IsClosed C := ((isCompact_closedBall _ _).image K.smooth_foot.continuous).isClosed
  have hn : x ∈ Cᶜ := by
    rintro ⟨p,hp,hx'⟩
    exact hx ⟨p,(mem_closedBall_zero_iff.mp hp).trans_lt hb,hx'⟩
  filter_upwards [hs.isOpen_compl.eventually_mem hn] with y hy t
  by_cases hm : ∃ p, K.uses y p
  · obtain ⟨p,hp,rfl⟩ := hm
    have hbp : b ≤ ‖p‖ := le_of_not_ge fun h' => hy ⟨p,mem_closedBall_zero_iff.mpr h',rfl⟩
    rw [Data.play,K.on_foot _ _ hp,hc t p hp.le hbp,K.base p hp.le]
  exact K.outside _ _ hm

theorem exterior {x : S} (hx : ¬ ∃ p, K.uses x p) (t : ℝ) :
    ∀ᶠ z : ℝ × P in 𝓝 (t,0), K.play A z.1 (param x z.2) = f (param x z.2) := by
  have ht : Tendsto (fun z : ℝ × P => param x z.2) (𝓝 (t,0)) (𝓝 x) := by
    simpa [comp_def] using (((param_smooth x).continuous.comp (continuous_snd (X:=ℝ))).tendsto (t,0))
  exact (ht.eventually (h.outside_germ K hx)).mono fun z hz => hz z.1

end FilmOn
end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.inverse_foot
#print axioms SphereQ.Finger.FilmOn.exterior
