import AccessPath
import AccessSides

/-!
# Reducing changes of chamber to actual wall passages

A finite derivation consists of travel in the complement, the explicit
wall switch, reversal and concatenation. The chart sizes of all switches
may be bounded by an arbitrary positive number. Each step carries the
model on the original sphere for every return sign assignment.
-/

noncomputable section
open Set Filter Function Metric
open WallSwitch (Wall Ambient origin)
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

variable {u : U} {f : Map} {a b : Y} {γ : Arc} {t : ℝ} {x : S} {δ : ℝ}

structure Door (u : U) (f : Map) (x : S) (C : Ambient) (L : ℝ) : Prop where
  wall : Wall f x u C L
  unique : ∀ y, f y = f x → y = x
  switch : ∀ η, ∀ he : ChartMovie.widthOK L η, ∀ k : WallSwitch.Signs, WallSwitch.Good k →
    let D := WallSwitch.bundle wall.positive he
    WallSwitch.LocalPassage L η k (WallSwitch.movie D η k) ∧
    Allowed u (WallSwitch.sphereMovie f C D η k) ∧
    Joined u (WallSwitch.attachment f C D η k 1) (WallSwitch.attachment f C D η k (-1))

inductive Walk (u : U) (f : Map) (δ : ℝ) : Y → Y → Prop where
  | free {y z} : JoinedIn (u \ range f) y z → Walk u f δ y z
  | cross {x C L} : L < δ → Door u f x C L →
      Walk u f δ (C.toWorld (origin L)) (C.toWorld (origin (-L)))
  | symm {y z} : Walk u f δ y z → Walk u f δ z y
  | trans {y z w} : Walk u f δ y z → Walk u f δ z w → Walk u f δ y w

theorem Door.nearby {x : S} {C : Ambient} {L : ℝ} (h : Door u f x C L)
    (hδ : L < δ) {y : Y} (hy : y ∉ range f) (hsize : ‖C.toLocal y‖ ≤ 10*L) :
    Walk u f δ (C.toWorld (origin L)) y := by
  let X := C.toLocal y
  have hL := h.wall.positive
  have hn : X.1 ≠ 0 := by
    intro hz
    have hm := (wall_criterion h.wall hsize).mpr hz
    rw [C.right] at hm
    exact hy hm
  have h₁ : ‖origin L‖ ≤ 10*L := by rw [origin_norm,abs_of_pos hL]; linarith
  have h₂ : ‖origin (-L)‖ ≤ 10*L := by rw [origin_norm,abs_neg,abs_of_pos hL]; linarith
  have he : C.toWorld X = y := C.right _
  rw [← he]
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · apply (Walk.cross hδ h).trans
    exact Walk.free (same_side h.wall h₂ hsize (e := -1)
      (by change 0 < -1 * -L; linarith) (by linarith))
  · exact Walk.free (same_side h.wall h₁ hsize (e := 1)
      (by change 0 < 1 * L; linarith) (by linarith))

theorem Passage.local_walk (h : Passage u f a b γ) (hf : Good u f) (hu : IsOpen u)
    (hδ : 0 < δ) (t : ℝ) :
    ∃ y : Y, y ∈ u \ range f ∧ (γ t ∉ range f → y = γ t) ∧
      ∀ᶠ s in 𝓝 t, γ s ∉ range f → Walk u f δ y (γ s) := by
  by_cases ht : γ t ∈ range f
  · obtain ⟨x,hx⟩ := ht
    have hi := h.single hx
    obtain ⟨C,r,hr,hw⟩ := WallSwitch.change_of_chamber hf hi (hu.mem_nhds (hf.inside x))
    let L := min r δ / 2
    have hp : 0 < min r δ := lt_min hr hδ
    have hl : 0 < L := half_pos hp
    have hm : L < r := (half_lt_self hp).trans_le (min_le_left _ _)
    have hd : L < δ := (half_lt_self hp).trans_le (min_le_right _ _)
    obtain ⟨H,hH⟩ := hw L ⟨hl,hm⟩
    have hdoor : Door u f x C L := by
      refine ⟨H,hi,?_⟩
      intro η he k hk
      obtain ⟨h₁,h₂,_,_,_,h₃⟩ := hH η he k hk
      exact ⟨h₁,h₂,h₃⟩
    have hsize : ‖origin L‖ ≤ 10*L := by rw [origin_norm,abs_of_pos hl]; linarith
    refine ⟨C.toWorld (origin L),side_free H hsize (e := 1) (by simpa [origin] using hl),
      fun hn => (hn ⟨x,hx⟩).elim,?_⟩
    have hc : Continuous (fun s => ‖C.toLocal (γ s)‖) :=
      (C.inverse_smooth.continuous.comp h.smooth.continuous).norm
    have hnear : ‖C.toLocal (γ t)‖ < 10*L := by
      rw [← hx,← H.center,C.left,norm_zero]
      positivity
    filter_upwards [(hc.tendsto t).eventually (gt_mem_nhds hnear)] with s hs
    exact fun hn => hdoor.nearby hd hn hs.le
  · have ho : IsOpen (u \ range f) := hu.sdiff (isCompact_range hf.imm.1.continuous).isClosed
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho _ ⟨h.inside t,ht⟩
    refine ⟨γ t,⟨h.inside t,ht⟩,fun _ => rfl,?_⟩
    filter_upwards [h.smooth.continuous.continuousAt.eventually_mem (ball_mem_nhds (γ t) hr)]
      with s hs
    intro _
    have hc := (convex_ball (γ t) r).isPathConnected ⟨_,mem_ball_self hr⟩
    exact Walk.free ((hc.joinedIn _ (mem_ball_self hr) _ hs).mono hsub)

theorem Passage.walk (h : Passage u f a b γ) (hf : Good u f) (hu : IsOpen u)
    (hδ : 0 < δ) : Walk u f δ a b := by
  choose y hy he hn using h.local_walk hf hu hδ
  let R := fun s t => Walk u f δ (y s) (y t)
  have near : ∀ t ∈ (univ : Set ℝ), ∀ᶠ s in 𝓝[univ] t, R t s := by
    intro t _
    rw [nhdsWithin_univ]
    have hc := ((h.finite hf.imm).sdiff (t := {t})).isClosed.isOpen_compl
    have ht : t ∈ (hits f γ \ {t})ᶜ := by simp
    filter_upwards [hc.eventually_mem ht,hn t] with s hs hts
    by_cases hst : s = t
    · subst s
      exact Walk.free (JoinedIn.refl (hy t))
    · have hh : γ s ∉ range f := fun h' => hs ⟨h',hst⟩
      unfold R
      rw [he s hh]
      exact hts hh
  have hh := isPreconnected_univ.induction₂ R near
    (fun _ _ _ _ _ _ h₁ h₂ => Walk.trans h₁ h₂) (fun _ _ _ _ h₁ => Walk.symm h₁)
    (mem_univ 0) (mem_univ 1)
  have h₀ : y 0 = a := (he 0 (by rw [h.before _ le_rfl]; exact h.left)).trans
    (h.before _ le_rfl)
  have h₁ : y 1 = b := (he 1 (by rw [h.after _ le_rfl]; exact h.right)).trans
    (h.after _ le_rfl)
  unfold R at hh
  rwa [h₀,h₁] at hh

end SphereQ.Access
end
#print axioms SphereQ.Access.Passage.walk
