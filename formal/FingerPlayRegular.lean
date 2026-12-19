import FingerPlayFoot

/-! # Smoothness and rank of the pasted movie -/
noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Finger.FilmOn
open Tubes (Section)

variable {u : U} {f : Map} {A : Film} (K : Data u f) (h : FilmOn K.toShape A)

theorem interior {p : P} (hp : ‖p‖ < K.rim) (t : ℝ) :
    ∃ β : P → P, ContDiffAt ℝ ∞ β 0 ∧ β 0 = p ∧ Injective (fderiv ℝ β 0) ∧
      ∀ᶠ z : ℝ × P in 𝓝 (t,0),
        K.play A z.1 (param (K.foot p) z.2) = K.tube (A z.1 (β z.2)) := by
  obtain ⟨β,hβ,h₀,hi,hb⟩ := K.inverse_foot hp
  refine ⟨β,hβ,h₀,hi,?_⟩
  filter_upwards [(continuous_snd.tendsto (t,0)).eventually hb] with z hz
  rw [Data.play,← hz.1,K.on_foot _ _ hz.2]

include h

theorem regular : Regular (K.play A) := by
  apply regular_of_charts
  intro t x
  change ContDiffAt ℝ ∞ (fun z : ℝ × P => K.play A z.1 (param x z.2)) (t,ctr x) ∧
    Injective (fderiv ℝ (K.play A t ∘ param x) (ctr x))
  rw [center_zero]
  by_cases he : ∃ p, K.uses x p
  · obtain ⟨p,hp,rfl⟩ := he
    obtain ⟨β,hβ,h₀,hi,hb⟩ := interior (A:=A) K hp t
    have hm : ‖β 0‖ ≤ K.rim := by rw [h₀]; exact hp.le
    have hs : ContDiffAt ℝ ∞ (uncurry A) (t,β 0) := h.smooth _ _ hm
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × P => K.tube (A z.1 (β z.2))) (t,0) :=
      K.smooth.contDiffAt.comp (t,0) (f:=fun z : ℝ × P => A z.1 (β z.2))
        (hs.comp (t,0) (f:=fun z : ℝ × P => (z.1,β z.2))
          (contDiffAt_fst.prodMk (hβ.comp (t,(0:P)) (f:=Prod.snd) contDiffAt_snd)))
    have hd : ContDiffAt ℝ ∞ (A t) (β 0) :=
      hs.comp (β 0) (f:=Prod.mk t) (contDiffAt_const.prodMk contDiffAt_id)
    have hr := WallSwitch.rank_comp hd K.smooth.contDiffAt (h.rank t (β 0) hm)
      (K.rank _ (h.image t _ hm))
    exact ChartMovie.Pasting.congr_regular
      (G:=fun s => (K.tube ∘ A s) ∘ β) (φ:=param (K.foot p))
      hb hc (WallSwitch.rank_comp hβ (K.smooth.contDiffAt.comp (β 0) hd) hi hr)
  · have hs : ContDiff ℝ ∞ (f ∘ param x) :=
      (K.good.imm.1.comp (param_smooth x)).contDiff
    have hi : Injective (fderiv ℝ (f ∘ param x) (ctr x)) :=
      (inj_iff f x (K.good.imm.1 x)).mp (K.good.imm.2 x)
    rw [center_zero] at hi
    exact ChartMovie.Pasting.congr_regular (G:=fun _ => f ∘ param x) (φ:=param x)
      (h.exterior K he t) (hs.comp contDiff_snd).contDiffAt hi

theorem inside : ∀ t x, K.play A t x ∈ u := by
  intro t x
  by_cases he : ∃ p, K.uses x p
  · obtain ⟨p,hp,rfl⟩ := he
    rw [Data.play,K.on_foot _ _ hp]
    exact K.inside _ (h.image _ _ hp.le)
  rw [Data.play,K.outside _ _ he]
  exact K.good.inside x

end SphereQ.Finger.FilmOn
end
#print axioms SphereQ.Finger.FilmOn.regular
