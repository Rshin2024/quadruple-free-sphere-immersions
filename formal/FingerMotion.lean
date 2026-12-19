import FingerCap
import FingerClock

/-! # The axial displacement preserves the rank of the disk -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger
open Tubes (Section)

structure InShell (K : Shape) (A : Film) : Prop where
  smooth : ∀ t p, ‖p‖ ≤ K.rim → ContDiffAt ℝ ∞ (uncurry A) (t,p)
  rank : ∀ t p, ‖p‖ ≤ K.rim → Injective (fderiv ℝ (A t) p)
  distinct : ∀ t, InjOn (A t) (closedBall 0 K.rim)
  image : ∀ t p, ‖p‖ ≤ K.rim → K.Envelope (A t p)
  collar : ∃ b < K.rim, ∀ t p, ‖p‖ ≤ K.rim → b ≤ ‖p‖ → A t p = (K.stop,p)

namespace Shape
variable (K : Shape) {s : ℝ}

theorem push_smooth (s : ℝ) : ContDiff ℝ ∞ (K.push s) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul K.eject_smooth)

theorem slide_smooth : ContDiff ℝ ∞ (uncurry K.slide) :=
  (((contDiff_const.sub contDiff_fst).mul contDiff_snd.fst).add
    (contDiff_fst.mul (K.eject_smooth.comp contDiff_snd.fst))).prodMk contDiff_snd.snd

theorem slide_injective (hs : s ∈ I) : Injective (K.slide s) := by
  intro v w he
  have h := Prod.mk.inj he
  exact Prod.ext ((K.push_mono hs).injective h.1) h.2

theorem slide_chart (hs : s ∈ I) : WallSwitch.Chart (K.slide s) := by
  refine ⟨((K.push_smooth s).comp contDiff_fst).prodMk contDiff_snd,
    K.slide_injective hs,fun z => ?_⟩
  have ht := ((K.push_smooth s).differentiable (by simp) z.1).hasDerivAt
  have h := (ht.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜:=ℝ) (p:=z))).prodMk
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=z))
  change Injective (fderiv ℝ (fun x : Section => ((K.push s ∘ Prod.fst) x,x.2)) z)
  rw [h.fderiv]
  intro a b ha
  have he : a.1 * deriv (K.push s) z.1 = b.1 * deriv (K.push s) z.1 := congrArg Prod.fst ha
  have hh := congrArg Prod.snd ha
  exact Prod.ext (mul_right_cancel₀ (K.push_speed hs _).ne' he) hh

def moving (A : Film) (σ : ℝ → ℝ) : Film := fun t => K.slide (σ t) ∘ A t

@[simp] theorem slide_ground (s : ℝ) (p : P) : K.slide s (K.stop,p) = (K.stop,p) :=
  Prod.ext (K.push_late s K.before_foot.le) rfl

@[simp] theorem slide_zero (z : Section) : K.slide 0 z = z :=
  Prod.ext (K.push_zero _) rfl

end Shape

variable {K : Shape} {A : Film} {σ : ℝ → ℝ} {p : P} {t : ℝ}

theorem InShell.apply (h : InShell K A) (hs : ContDiff ℝ ∞ σ) (hm : ∀ t, σ t ∈ I) :
    FilmOn K (K.moving A σ) := by
  obtain ⟨b,hb,hc⟩ := h.collar
  refine ⟨?_,?_,?_,fun t p hp => (h.image _ _ hp).slide (hm t),b,hb,?_⟩
  · intro t p hp
    exact K.slide_smooth.comp_contDiffAt (t,p) (f:=fun z : ℝ × P => (σ z.1,A z.1 z.2))
      ((hs.comp contDiff_fst).contDiffAt.prodMk (h.smooth _ _ hp))
  · intro t p hp
    have hh : ContDiffAt ℝ ∞ (A t) p :=
      (h.smooth t p hp).comp p (f:=Prod.mk t) (contDiffAt_const.prodMk contDiffAt_id)
    have hq := K.slide_chart (hm t)
    exact WallSwitch.rank_comp hh hq.smooth.contDiffAt (h.rank _ _ hp) (hq.rank _)
  · exact fun t _ hp _ hq he => h.distinct t hp hq (K.slide_injective (hm t) he)
  intro t p hp hq
  simp only [Shape.moving,comp_apply,hc t p hp hq,Shape.slide_ground]

theorem InShell.positive (h : InShell K A) (t : ℝ) (hp : ‖p‖ ≤ K.rim) :
    K.slide 1 (A t p) ≠ 0 := by
  have hh := K.eject_pos (h.image t _ hp).lower
  intro he
  have hz : K.push 1 (A t p).1 = 0 := congrArg Prod.fst he
  exact hh.ne' ((K.push_one _).symm.trans hz)

theorem scaled_sizes (K : Shape) (hs : t ∈ Ioc (0:ℝ) 1) :
    MarkedRound.Sizes (t*K.radius) (t*K.width) (t*K.elbow)
      (K.stop + t*K.radius) K.rim := by
  have hw := K.sizes
  refine ⟨mul_pos hs.1 hw.pos,mul_pos hs.1 hw.width,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hw.thin hs.1.le]
  · linarith only [mul_lt_mul_of_pos_left hw.join hs.1]
  · linarith only [mul_le_mul_of_nonneg_left hw.stem hs.1.le,
      mul_le_mul_of_nonneg_right hs.2 K.stop_pos.le]
  linarith only [mul_lt_mul_of_pos_left hw.rim hs.1,
    mul_le_mul_of_nonneg_right hs.2 K.rpos.le]

def Shape.shrunk (K : Shape) (t : ℝ) :=
  capsule (t*K.radius) (t*K.width) (t*K.elbow) K.stop

@[simp] theorem Shape.at_one (K : Shape) : K.shrunk 1 = K.initial := by
  simp only [Shape.shrunk,one_mul];rfl

theorem Shape.scale_shell (K : Shape) (hs : ContDiff ℝ ∞ σ)
    (h₀ : ∀ t, σ t ∈ Ioc (0:ℝ) 1) :
    InShell K (fun t => K.shrunk (σ t)) := by
  have hh (t) := scaled_sizes K (h₀ t)
  have hl (t) := (hh t).round.profile
  refine ⟨?_,fun t _ hp => surface_rank (hl t) _ hp,fun t => surface_inj (hl t) _,
    ?_,K.elbow+2*K.width,K.sizes.rim,?_⟩
  · have hr : ContDiff ℝ ∞ (fun z : ℝ × P =>
        revolve (cap (σ z.1*K.radius) (σ z.1*K.width) (σ z.1*K.elbow) K.stop) z.2) :=
      Tubes.Adjust.revolve_smooth (R:=K.rim)
        ((hs.comp contDiff_fst).mul contDiff_const)
        ((hs.comp contDiff_fst).mul contDiff_const)
        (contDiff_const.add ((hs.comp contDiff_fst).mul contDiff_const))
        ((hs.comp contDiff_fst).mul contDiff_const) contDiff_snd (fun z => hh z.1)
    exact fun _ _ _ => ((hr.snd.sub ((hs.comp contDiff_fst).mul contDiff_const)).prodMk
      hr.fst).contDiffAt
  · intro t p hp
    exact capsule_envelope (hh t) (mul_le_of_le_one_left K.positive.le (h₀ t).2)
      (mul_le_of_le_one_left K.wpos.le (h₀ t).2) hp
  intro t p _ hv
  apply capsule_flat (hh t)
  linarith only [hv,mul_le_of_le_one_left K.wpos.le (h₀ t).2,
    mul_le_of_le_one_left K.jpos.le (h₀ t).2]

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Shape.scale_shell
