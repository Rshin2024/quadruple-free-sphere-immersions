import FingerRecede

/-!
# The class of a finger with a pole at an isolated triple

The local passage begins at the given finger. Its exterior is stationary.
The other end can be joined to the original immersion by withdrawal.
Consequently the marked construction gives the opposite class of
a genuine four-finger insertion. No restriction on the exit direction
is used in the comparison.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Valid Fits Represents)

variable {u : U} {f : Map} {x y : Classes u}

namespace Data
variable (K : Data u f)

def move := K.play K.toShape.cross

@[simp] theorem move_start : K.move 0 = K.bubble := by
  rw [move,play,Shape.cross_start];rfl

@[simp] theorem move_end : K.move 1 = released K := by
  rw [move,play,Shape.cross_end];rfl

theorem move_regular : SphereQ.Regular K.move := K.toShape.cross_film.regular K

theorem move_crossing :
    MarkedTime.Crossing K.move (1/2) (K.tube 0) K.four :=
  K.toShape.cross_film.crossing K K.toShape.passage

theorem bubble_good : Good u K.bubble := by
  rw [← K.move_start]
  refine ⟨K.move_regular.2 _,K.toShape.cross_film.free K 0 ?_,
    K.toShape.cross_film.inside K 0⟩
  intro p hp he
  have hh := ((K.toShape.cross_origin 0 p hp).mp he).1
  norm_num at hh

theorem exchange (hu : IsOpen u) (hf : At u f x) (hg : At u K.bubble y) :
    Reciprocal u x y := by
  have he : At u (K.move 1) x := by
    rw [K.move_end];exact hf.transport (withdrawal K).symm
  have h := K.move_crossing.reciprocal K.move_regular hu
    (K.toShape.cross_film.inside K)
    (show At u (K.move 0) y by rw [K.move_start];exact hg) he
  exact ⟨h.2,h.1⟩

def exterior : Set S :=
  {x | K.reserve^2 ≤ normSq (K.bubble x - K.tube 0)}

theorem exterior_fixed (h : Round K) (t : ℝ) {x : S} (hx : x ∈ K.exterior) :
    K.move t x = K.bubble x := by
  by_cases he : ∃ p, K.uses x p
  · obtain ⟨p,hp,rfl⟩ := he
    unfold move play bubble
    rw [K.on_foot _ _ hp,K.on_foot _ _ hp]
    change K.tube (K.toShape.slide (K.toShape.phase t) (K.initial p)) = _
    have hl : 8*K.toShape.h ≤ (K.initial p).1 := by
      by_contra! hv
      have ht := (K.toShape.constant_shell.image 0 p hp.le).early hv.le
      obtain ⟨T,hT,hcin⟩ := h
      change K.reserve^2 ≤ normSq (K.plug K.initial (K.foot p)-K.tube 0) at hx
      rw [K.on_foot _ _ hp,hcin _ ht,add_sub_cancel_left,hT] at hx
      exact ht.not_ge hx
    rw [Shape.slide,K.toShape.push_late _ hl,Prod.eta]
  rw [move,play,bubble,K.outside _ _ he,K.outside _ _ he]

theorem local_passage (h : Round K) :
    ∃ F : Movie, SphereQ.Regular F ∧ F 0 = K.bubble ∧ Joined u (F 1) f ∧
      (∀ t x, F t x ∈ u) ∧ (∀ t x, x ∈ K.exterior → F t x = K.bubble x) ∧
      TransverseOn F 0 1 ∧ (times F 0 1).ncard = 1 := by
  obtain ⟨F,hf,h0,h1,ht,hc,hs,ha⟩ := K.move_crossing.correct K.move_regular
  refine ⟨F,hf,h0.trans K.move_start,by rw [h1,K.move_end];exact withdrawal K,?_,?_,ht,hc⟩
  · intro t x
    obtain ⟨s,he⟩ := ha t x
    rw [he];exact K.toShape.cross_film.inside K s x
  intro t x hx
  exact (hs x (fun s => (K.exterior_fixed h s hx).trans (congrFun K.move_start x).symm) t).trans
    (congrFun K.move_start x)

end Data

theorem marked_insertion (K : Data univ f) {N : Attachments.Kit} {j : Tubes.Width}
    {z : C} (hn : Valid univ f N) (hj : Fits N j)
    (he : Represents univ f N j z) : At univ K.bubble z := by
  obtain ⟨x,hx⟩ := At.exists K.good
  obtain ⟨y,hy⟩ := At.exists K.bubble_good
  have hh := K.exchange isOpen_univ hx hy
  have hz : Applied univ x z := ⟨f,hx,N,hn,j,hj,he⟩
  exact insertion_unique hh.1 hz ▸ hy

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.local_passage
#print axioms SphereQ.Finger.Data.exchange
#print axioms SphereQ.Finger.marked_insertion
