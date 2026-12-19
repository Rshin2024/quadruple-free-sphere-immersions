import TubeFoot

/-!
# The protected terminal configuration

The four equations below are independent of the moving port phases,
of the chosen charts on the feet and of the exterior routing. They
contain the exact neck interpolation. Their only spatial triples are
the eight prescribed ones, all in the interior of the reserved ball.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedBendBridge (rearRadius)
open MarkedTips (TipPatch BubblePatch tripleLocus sqLen)
open WallSwitch (ordinary bubble)

variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J} {p : P} {X : Y}

def incidence (a : ℝ) (W : Width) (X : Y) (i : J) : Prop :=
  let q := projection i X
  (-(shift a i) ≤ q) ∧ normSq X - q^2 = rearRadius (rad a i) (W i) (q+shift a i-rad a i)^2

theorem incidence_zero (a : ℝ) (W : Width) (X : Y) :
    incidence a W X 0 ↔ ordinary a (W 0) X.1 X.2.1 X.2.2 := by
  simp [incidence,projection,shift,rad,ordinary,normSq]
  ring_nf
  exact fun _ => trivial

theorem incidence_one (a : ℝ) (W : Width) (X : Y) :
    incidence a W X 1 ↔ ordinary a (W 1) X.2.1 X.2.2 X.1 := by
  simp [incidence,projection,shift,rad,ordinary,normSq]
  ring_nf
  exact fun _ => trivial

theorem incidence_two (a : ℝ) (W : Width) (X : Y) :
    incidence a W X 2 ↔ ordinary a (W 2) X.2.2 X.1 X.2.1 := by
  simp [incidence,projection,shift,rad,ordinary,normSq]

theorem incidence_three (a : ℝ) (W : Width) (X : Y) :
    incidence a W X 3 ↔ bubble a (W 3) X.1 X.2.1 X.2.2 := by
  simp [incidence,projection,shift,rad,bubble,normSq,sqLen]

theorem tip_good {η : ℝ} (ha : 0 < a) (hη : ChartMovie.widthOK a η) :
    TipPatch (a/100) (ordinary a η) := by
  have hρ : 0 < a/100 := by positivity
  have hmax : η ∈ Icc 0 (a/100) := ⟨hη.1.le,by linarith [hη.2]⟩
  have hbound {x y z : ℝ} (h : ordinary a η x y z) : y^2 + z^2 ≤ (a/100)^2 :=
    h.2.trans_le (MarkedRound.rear_bound hρ hmax _)
  constructor
  · intro x y z hx
    have h := (MarkedRound.localTip_good ha (ChartMovie.fine hη) 0).front (y:=y) (z:=z) hx
    rw [MarkedRound.localTip_iff] at h
    change sqLen x y z ≤ (a/3)^2 ∧ ordinary a η x y z ↔ _ at h
    refine ⟨fun ho => h.mp ⟨?_,ho⟩,fun ho => (h.mpr ho).2⟩
    unfold sqLen
    have hl := ho.1
    have hu : x^2 ≤ (a/100)^2 := sq_le_sq' hx (by linarith)
    nlinarith [hbound ho]
  · intro x y z hx _
    exact ⟨abs_le_of_sq_le_sq (by linarith [hbound hx,sq_nonneg z]) hρ.le,
      abs_le_of_sq_le_sq (by linarith [hbound hx,sq_nonneg y]) hρ.le⟩

def relativeTriples (a : ℝ) (W : Width) :=
  tripleLocus (ordinary a (W 0)) (ordinary a (W 1)) (ordinary a (W 2)) (bubble a (W 3))

theorem triples_iff (a : ℝ) (W : Width) (X : Y) :
    X ∈ relativeTriples a W ↔ MarkedRound.threeOfFour (incidence a W X) := by
  rw [MarkedRound.threeOfFour,incidence_zero,incidence_one,incidence_two,incidence_three]
  rfl

namespace Safe
variable {D : Data F u L} (H : Safe D a W)
include H

theorem no_common (X : Y) : ¬ ∀ i, incidence a W X i := by
  intro h
  apply MarkedTips.no_trimmed_quadruple (x:=X.1) (y:=X.2.1) (z:=X.2.2)
    (by linarith [H.size.1] : 0 < a/10000) (by linarith [H.size.1] : a/10000 < a/100/10)
    (tip_good H.size.1 (H.fit 0).1) (tip_good H.size.1 (H.fit 1).1)
    (tip_good H.size.1 (H.fit 2).1) (WallSwitch.bubble_good H.size.1 (H.fit 3).1)
  exact ⟨(incidence_zero _ _ _).mp (h 0),(incidence_one _ _ _).mp (h 1),
    (incidence_two _ _ _).mp (h 2),(incidence_three _ _ _).mp (h 3)⟩

theorem count : (relativeTriples a W).ncard = 8 :=
  MarkedTips.eight_triples (by linarith [H.size.1] : 0 < a/10000)
    (by linarith [H.size.1] : a/10000 < a/100/10)
    (tip_good H.size.1 (H.fit 0).1) (tip_good H.size.1 (H.fit 1).1)
    (tip_good H.size.1 (H.fit 2).1) (WallSwitch.bubble_good H.size.1 (H.fit 3).1)

theorem triple_bound (h : X ∈ relativeTriples a W) : normSq X < (L/12)^2 := by
  have ha := H.size.1
  have hr : 0 < a/100 := by positivity
  have hB : normSq X ≤ (2*(a/100))^2 := by
    have h0 := tip_good ha (H.fit 0).1
    have h1 := tip_good ha (H.fit 1).1
    have h2 := tip_good ha (H.fit 2).1
    rw [triples_iff,MarkedRound.threeOfFour,incidence_zero,incidence_one,incidence_two,
        incidence_three] at h
    rcases h with (⟨h₀,h₁,_⟩|⟨h₀,h₁,_⟩)|(⟨h₁,h₂,_⟩|⟨h₂,h₀,_⟩)
    · exact MarkedTips.tip_in_double_radius hr ((MarkedTips.trimmed_pair_iff hr h0 h1).mp ⟨h₀,h₁⟩).1
    · exact MarkedTips.tip_in_double_radius hr ((MarkedTips.trimmed_pair_iff hr h0 h1).mp ⟨h₀,h₁⟩).1
    · have hh := MarkedTips.tip_in_double_radius hr ((MarkedTips.trimmed_pair_iff hr h1 h2).mp ⟨h₁,h₂⟩).1
      unfold sqLen at hh
      unfold normSq; linarith
    · have hh := MarkedTips.tip_in_double_radius hr ((MarkedTips.trimmed_pair_iff hr h2 h0).mp ⟨h₂,h₀⟩).1
      unfold sqLen at hh
      unfold normSq; linarith
  exact hB.trans_lt ((sq_lt_sq₀ (by positivity) (by linarith [H.size.2])).mpr
    (by linarith [H.size.2]))

end Safe

theorem Data.port_iff (D : Data F u L) (ht : t ∈ Icc (0:ℝ) 1)
    (a : ℝ) (W : Width) (i : J) (z : Section) :
    incidence a W (D.port i t z) i ↔ Shape a W i z := by
  simp only [incidence,Shape,D.axial t ht,D.euclidean t ht,add_sub_cancel_left]

end SphereQ.Tubes
end
