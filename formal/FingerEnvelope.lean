import FingerSlide

/-! # An envelope shared by the original capsule and all smaller ones -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger.Shape
open Tubes (Section)

def Envelope (K : Shape) (z : Section) :=
  z.1^2 + ‖z.2‖^2 ≤ K.radius^2 ∨
  z.1 ∈ Icc 0 K.stop ∧ (‖z.2‖ ≤ 2*K.width ∨ z.1 = K.stop ∧ ‖z.2‖ ≤ K.rim)

variable {K : Shape} {z : Section} {s : ℝ}

theorem Envelope.lower (h : Envelope K z) : -K.radius ≤ z.1 := by
  rcases h with hh|hh
  · nlinarith [K.positive,sq_nonneg ‖z.2‖]
  linarith [hh.1.1,K.positive]

theorem Envelope.thin (h : Envelope K z) (hz : z.1 ≤ 8*K.h) : ‖z.2‖ ≤ K.radius := by
  rcases h with hh|hh
  · exact le_of_sq_le_sq (by linarith [sq_nonneg z.1]) K.positive.le
  rcases hh.2 with ht|ht
  · linarith [K.sizes.thin,K.positive]
  linarith [ht.1,K.before_foot]

theorem Envelope.solid (h : Envelope K z) : z ∈ K.solid := by
  rcases h with hh|hh
  · exact .inl (hh.trans_lt ((sq_lt_sq₀ K.positive.le K.reserve_pos.le).mpr K.fits))
  exact .inr hh

theorem Envelope.early (h : Envelope K z) (hz : z.1 ≤ 8*K.h) :
    z.1^2 + ‖z.2‖^2 < K.reserve^2 := by
  rcases le_total 0 z.1 with hq|hq
  · exact (add_le_add ((sq_le_sq₀ hq (hq.trans hz)).mpr hz)
      ((sq_le_sq₀ (norm_nonneg _) K.positive.le).mpr (h.thin hz))).trans_lt K.hbound
  rcases h with hh|hh
  · exact hh.trans_lt ((sq_lt_sq₀ K.positive.le K.reserve_pos.le).mpr K.fits)
  have he := hq.antisymm hh.1.1
  have hp := Envelope.thin (K:=K) (z:=z) (.inr hh) hz
  nlinarith only [he,(sq_le_sq₀ (norm_nonneg _) K.positive.le).mpr hp,
    (sq_lt_sq₀ K.positive.le K.reserve_pos.le).mpr K.fits]

theorem Envelope.slide_early (h : Envelope K z) (hz : z.1 ≤ 8*K.h) (hs : s ∈ I) :
    (K.slide s z).1^2 + ‖(K.slide s z).2‖^2 < K.reserve^2 := by
  have hq : K.push s z.1 ≤ 8*K.h :=
    ((K.push_mono hs).monotone hz).trans_eq (K.push_late s le_rfl)
  change (K.push s z.1)^2 + ‖z.2‖^2 < _
  rcases le_total 0 (K.push s z.1) with h1|h1
  · exact (add_le_add ((sq_le_sq₀ h1 (h1.trans hq)).mpr hq)
      ((sq_le_sq₀ (norm_nonneg _) K.positive.le).mpr (h.thin hz))).trans_lt K.hbound
  have hp := K.eject_pos h.lower
  have h2 : z.1 ≤ K.push s z.1 := by
    have h3 : z.1 ≤ 0 := by
      by_contra! hbad
      exact h1.not_gt (mix_pos hs hbad hp)
    unfold push mix
    nlinarith [hs.1]
  have hh : (K.push s z.1)^2 ≤ z.1^2 := by nlinarith
  linarith only [hh,h.early hz]

theorem Envelope.slide (h : Envelope K z) (hs : s ∈ I) :
    K.slide s z ∈ K.solid := by
  rcases le_total z.1 (8*K.h) with hz|hz
  · exact .inl (h.slide_early hz hs)
  rw [Shape.slide,K.push_late s hz,Prod.eta]
  exact h.solid

end SphereQ.Finger.Shape
end
