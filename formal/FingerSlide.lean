import FingerFilm

/-!
# Moving the pole through the marked point

An increasing change of axial station sends the initial pole to the
positive side. It is the identity from station 8h on. The motion
therefore takes place in the reserved ball even when the end radius
is very close to the radius of that ball.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger.Shape
open Tubes (Section)
open MarkedRound (interpolate)

variable (K : Shape) {q rate : ℝ}

def h := min (K.radius/4) ((K.reserve-K.radius)/16)
def slope := K.h / (K.radius+8*K.h)
def spring (q : ℝ) := K.h + K.slope*(q+K.radius)
def eject := interpolate (4*K.h) (8*K.h) K.spring id
def push (s q : ℝ) := mix s q (K.eject q)
def slide (s : ℝ) (v : Section) : Section := (K.push s v.1,v.2)

theorem hpos : 0 < K.h :=
  lt_min (by linarith [K.positive]) (by linarith [K.fits])

theorem hsmall : 4*K.h ≤ K.radius :=
  by have : K.h ≤ K.radius/4 := min_le_left _ _;linarith

theorem space : K.radius + 8*K.h < K.reserve := by
  have : K.h ≤ (K.reserve-K.radius)/16 := min_le_right _ _
  linarith [K.fits]

theorem before_foot : 8*K.h < K.stop := by linarith [K.space,K.positive,K.long]

theorem hbound : (8*K.h)^2 + K.radius^2 < K.reserve^2 := by
  have h₀ := sq_lt_sq₀ (show 0 ≤ K.radius+8*K.h by linarith [K.hpos,K.positive])
    K.reserve_pos.le
  nlinarith [h₀.mpr K.space,mul_pos K.hpos K.positive]

theorem slope_pos : 0 < K.slope := div_pos K.hpos (by linarith [K.positive,K.hpos])

theorem slope_bound : 8*K.slope < 1 := by
  rw [slope,← mul_div_assoc,div_lt_one (by linarith [K.positive,K.hpos])]
  linarith [K.positive]

theorem spring_speed (q : ℝ) : HasDerivAt K.spring K.slope q :=
  ((((hasDerivAt_id' q).add_const K.radius).const_mul K.slope).const_add K.h).congr_deriv
    (mul_one _)

theorem spring_smooth : ContDiff ℝ ∞ K.spring :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem eject_early (hq : q ≤ 4*K.h) : K.eject q = K.spring q :=
  MarkedRound.start (by linarith [K.hpos]) hq _ _

theorem eject_late (hq : 8*K.h ≤ q) : K.eject q = q :=
  MarkedRound.finish (by linarith [K.hpos]) hq _ _

theorem eject_smooth : ContDiff ℝ ∞ K.eject :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    MarkedRound.interpolate_smooth _ _ K.spring_smooth.contDiffAt contDiffAt_id

theorem spring_low (hq : 4*K.h ≤ q) : K.spring q ≤ q := by
  have he : K.slope * (K.radius+8*K.h) = K.h :=
    div_mul_cancel₀ _ (by linarith [K.positive,K.hpos])
  have hl := mul_nonneg K.slope_pos.le K.hpos.le
  have h₀ : 0 ≤ q := by linarith [K.hpos]
  unfold spring
  nlinarith only [mul_le_mul_of_nonneg_right K.slope_bound.le h₀,he,hq,hl,K.hpos]

theorem eject_speed (q : ℝ) : 0 < deriv K.eject q := by
  rcases lt_or_ge q (4*K.h) with hq|hq
  · have he : K.eject =ᶠ[𝓝 q] K.spring := by
      filter_upwards [gt_mem_nhds hq] with v hv;exact K.eject_early hv.le
    rw [he.deriv_eq,(K.spring_speed _).deriv]
    exact K.slope_pos
  apply MarkedRound.interpolate_speed (by linarith [K.hpos]) K.spring_smooth.contDiffAt
    contDiffAt_id _ _ (K.spring_low hq)
  · rw [(K.spring_speed _).deriv];exact K.slope_pos
  simp

theorem push_speed (hs : rate ∈ I) (q : ℝ) : 0 < deriv (K.push rate) q := by
  have he : deriv (K.push rate) q = mix rate (deriv id q) (deriv K.eject q) :=
    deriv_mix contDiffAt_id K.eject_smooth.contDiffAt
  rw [he]
  exact mix_pos hs (by simp) (K.eject_speed q)

theorem push_mono (hs : rate ∈ I) : StrictMono (K.push rate) :=
  strictMono_of_deriv_pos (K.push_speed hs)

theorem push_late (s : ℝ) (hq : 8*K.h ≤ q) : K.push s q = q := by
  rw [push,K.eject_late hq,mix_self]

@[simp] theorem push_zero (q : ℝ) : K.push 0 q = q := by simp [push,mix]
@[simp] theorem push_one (q : ℝ) : K.push 1 q = K.eject q := by simp [push,mix]

theorem eject_pole : K.eject (-K.radius) = K.h := by
  rw [K.eject_early (by linarith [K.hpos,K.positive])]
  simp [spring]

theorem eject_pos (hq : -K.radius ≤ q) : 0 < K.eject q :=
  (show 0 < K.eject (-K.radius) from K.eject_pole.symm ▸ K.hpos).trans_le
    ((strictMono_of_deriv_pos K.eject_speed).monotone hq)

end SphereQ.Finger.Shape
end
#print axioms SphereQ.Finger.Shape.push_speed
