import TubeMeridian

/-!
# Uniform allowance for shrinking the terminal assembly

The protected ball and the external routes stay fixed at scale L. Only
the tip radii change. The part of the cylinder exposed during shrinking
lies in the straight charts and is treated by the terminal equations.
Thus no positive lower bound on the varying scale enters the uniform
routing estimate.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J} {p : P}

theorem rad_mono (ha : a ≤ L) (i : J) : rad a i ≤ rad L i := by
  unfold rad
  split <;> linarith

theorem room_mono (ha : a ≤ L) (i : J) :
    3*rad a i - shift a i ≤ 3*rad L i - shift L i := by
  unfold rad shift
  split <;> linarith

def Layout.rescale (D : Layout L) (ha : a ∈ Ioc 0 L) : Layout a where
  positive := ha.1
  stop := D.stop
  join := D.join
  rim := D.rim
  long i := ha.2.trans (D.long i)
  room i := by linarith [room_mono ha.2 i,D.room i]
  lower i := by linarith [rad_mono ha.2 i,D.lower i]
  upper := D.upper

structure Safe (D : Data F u L) (a : ℝ) (W : Width) : Prop where
  ready : Ready D W
  size : a ∈ Ioc 0 L
  thin : ∀ i, W i ≤ a/1000000

namespace Safe
variable {D : Data F u L} (H : Safe D a W)

def layout := D.toLayout.rescale H.size

theorem fit : Fit H.layout W := by
  intro i
  have h := (H.ready.fit i).2
  refine ⟨⟨h.width,H.thin i⟩,rad_pos H.size.1 i,h.width,?_,H.layout.lower i,?_,h.rim⟩
  · unfold rad
    split <;> linarith [H.thin i,H.size.1]
  · change 3*rad a i + D.join i + W i ≤ D.stop i + shift a i
    linarith [room_mono H.size.2 i,h.stem]

abbrev atSec (i : J) (p : P) := H.layout.sec W i p

theorem section_bounds (hp : ‖p‖ ≤ D.rim i) :
    (H.atSec i p).1 ∈ Icc (-(shift a i)) (D.stop i) :=
  (H.layout.sec_bounds H.fit hp).1

theorem near_shape (hp : ‖p‖ ≤ D.rim i) (hl : (H.atSec i p).1 ≤ L/10) :
    Shape a W i (H.atSec i p) :=
  H.layout.sec_shape H.fit hp (hl.trans (by change L/10 ≤ D.stop i/10;linarith [D.long i]))

theorem near_size (hp : ‖p‖ ≤ D.rim i) (hl : (H.atSec i p).1 ≤ L/10) :
    ‖(H.atSec i p).2‖ ≤ a/100 :=
  H.layout.sec_head H.fit hp (hl.trans (by change L/10 ≤ D.stop i/10;linarith [D.long i]))

theorem section_thin (hp : ‖p‖ ≤ D.rim i) (hl : L/20 ≤ (H.atSec i p).1)
    (hg : (H.atSec i p).1 < D.stop i) : ‖(H.atSec i p).2‖ ≤ 2*W i :=
  H.layout.sec_thin_of_lt H.fit hp ((show a/20 ≤ L/20 by linarith [H.size.2]).trans hl) hg

theorem arm_eq (t : ℝ) (i : J) (p : P) :
    D.arm t a W i p = D.tube i t (H.atSec i p) := rfl

include H in
theorem collar (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ D.rim i)
    (ho : D.join i + 2*W i ≤ ‖p‖) : D.arm t a W i p = F t (D.foot i t p) := by
  rw [H.arm_eq]
  change D.tube i t (H.layout.sec W i p) = _
  rw [H.layout.flat H.fit ho]
  exact D.base t ht i p hp

include H in
theorem whole (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ D.rim i) :
    D.walk t a W (D.foot i t p) = D.arm t a W i p := by
  rcases hp.lt_or_eq with hp'|hp'
  · exact D.on_foot a ht W hp'
  have hc : D.join i + 2*W i ≤ ‖p‖ := by rw [hp']; exact (H.fit i).2.rim.le
  have ht' : D.tag t (D.foot i t p) = none := by
    cases h : D.tag t (D.foot i t p) with
    | none => rfl
    | some z =>
      obtain ⟨hr,he⟩ := D.some_tag h
      have he' := D.foot_sep t ht _ _ _ _ hr.le hp he
      rw [he'.1,he'.2] at hr
      exact (hr.ne hp').elim
  rw [H.collar ht hp hc,D.outside _ _ ht']

end Safe

end SphereQ.Tubes
end
