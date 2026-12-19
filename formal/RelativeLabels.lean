import RelativeDiagonal

/-!
# Path components at all three terminal triples

This identifies the indicator in the intersection number with the
side values in the earlier signed calculation, using the one actual
crossing of the diagonal and the sign of its normal derivative.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

abbrev testSide (a : Fin 3 → ℝ) (L η ε t : ℝ) :=
  Side (sphereBall (60*L)) (footprint (60*L) (20*L)) (bubble a L η) ε (pole t)

abbrev free (a : Fin 3 → ℝ) (L η : ℝ) :=
  air (sphereBall (60*L)) (footprint (60*L) (20*L)) (bubble a L η)

def positive (a : Fin 3 → ℝ) (L η σ t : ℝ) :=
  indicator (sphereBall (60*L)) (footprint (60*L) (20*L)) (bubble a L η) (-σ) (pole t)

variable {L η r σ t : ℝ} {a : Fin 3 → ℝ}

theorem center_inside (hL : 0 < L) : (0:Plane) ∈ footprint (60*L) (20*L) :=
  footprint_center (by rw [abs_of_pos (by positivity : 0 < 20*L)]; linarith)

theorem diagonal_offset (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (t : ℝ) :
    offset (bubble a L η) 0 (pole 1) t = pole (crossing L + t) := by
  rw [offset,bubble_center ha hL he]
  simp [pole]

theorem diagonal_bridge (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    ∃ r, crossing L - r ∈ Ioo 0 (crossing L) ∧ crossing L + r ∈ Ioo (crossing L) L ∧
      Bridge (sphereBall (60*L)) (footprint (60*L) (20*L)) (bubble a L η) 0 (pole 1) r := by
  have hc := crossing_bounds hL
  have h₀ := (other_bounds hL).1.trans hc.1
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min h₀ (sub_pos.mpr hc.2))
  obtain ⟨hr₀,hr₁⟩ := lt_min_iff.mp hr'
  have ht (t) (ht : t ∈ Icc (-r) r) : crossing L + t ∈ Icc 0 L :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨r,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    center_inside hL,?_,hr,?_,?_⟩
  · rw [bubble_pairing ha hL he]; positivity
  · intro s hs
    rw [diagonal_offset ha hL he]
    exact (diagonal_upper hL (ht s hs)).trans_lt (by linarith [sq_pos_of_pos hL])
  intro q _ s hs hq
  rw [diagonal_offset ha hL he,bubble_diagonal ha hL he (ht s hs)] at hq
  exact ⟨hq.1,by linarith [hq.2]⟩

theorem segment_free (ha : signOK a) (hL : 0 < L) (he : widthOK L η) {J : Set ℝ}
    (hJ : Convex ℝ J) (hs : J ⊆ Icc 0 L) (hn : crossing L ∉ J) {u t : ℝ} (hu : u ∈ J)
    (ht : t ∈ J) : JoinedIn (free a L η) (pole u) (pole t) := by
  have hj := (hJ.isPathConnected ⟨u,hu⟩).joinedIn u hu t ht
  have hp : Continuous pole := continuous_id.prodMk (continuous_id.prodMk continuous_id)
  refine (hj.map hp).mono ?_
  rintro _ ⟨s,hs',rfl⟩
  refine ⟨(diagonal_upper hL (hs hs')).trans_lt (by linarith [sq_pos_of_pos hL]),?_⟩
  rintro ⟨q,_,hq⟩
  exact hn (((bubble_diagonal ha hL he (hs hs')).mp hq).2 ▸ hs')

theorem sides (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    testSide a L η (-1) 0 ∧ testSide a L η 1 L ∧ testSide a L η (-1) (other L) := by
  obtain ⟨r,hr,hr',h⟩ := diagonal_bridge ha hL he
  have hsg : sgn (pairing (normal4 (bubble a L η) 0) (pole 1)) = 1 := by
    rw [bubble_pairing ha hL he]
    have hs : 0 < Real.sqrt 3 := by positivity
    simp [sgn,hs,hs.not_gt]
  have hplus := h.plus_side
  have hminus := h.minus_side
  rw [hsg,diagonal_offset ha hL he] at hplus
  rw [hsg,diagonal_offset ha hL he,← sub_eq_add_neg] at hminus
  have hc := crossing_bounds hL
  have h₀ := (other_bounds hL).1
  have hi : Ico (0:ℝ) (crossing L) ⊆ Icc 0 L := fun s hs => ⟨hs.1,(hs.2.trans hc.2).le⟩
  have hj : Ioc (crossing L) L ⊆ Icc 0 L := fun s hs =>
    ⟨(h₀.trans (hc.1.trans hs.1)).le,hs.2⟩
  exact ⟨hminus.move (segment_free ha hL he (convex_Ico _ _) hi (by simp)
      ⟨le_rfl,h₀.trans hc.1⟩ ⟨hr.1.le,hr.2⟩),
    hplus.move (segment_free ha hL he (convex_Ioc _ _) hj (by simp)
      ⟨hc.2,le_rfl⟩ ⟨hr'.1,hr'.2.le⟩),
    hminus.move (segment_free ha hL he (convex_Ico _ _) hi (by simp)
      ⟨h₀.le,hc.1⟩ ⟨hr.1.le,hr.2⟩)⟩

theorem positive_eq (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hσ : MarkedAdditional.Signs σ) :
    positive a L η σ 0 = (if sgn (side L σ 0) = 1 then 1 else 0) ∧
    positive a L η σ L = (if sgn (side L σ L) = 1 then 1 else 0) ∧
    positive a L η σ (other L) = (if sgn (side L σ (other L)) = 1 then 1 else 0) := by
  classical
  obtain ⟨h₀,h₁,h₂⟩ := sides ha hL he
  have hg := bubble_sheet ha hL he
  have hr := sphere_room (show 0 < 60*L by positivity)
  have hd : (footprint (60*L) (20*L)).Nonempty := ⟨0,center_inside hL⟩
  have n₀ := (hg.two_sides hr hd (ε := 1) (.inr rfl) h₀.mem).mp h₀
  have n₁ := (hg.two_sides hr hd (ε := 1) (.inr rfl) h₁.mem).not.mpr (not_not.mpr h₁)
  have n₂ := (hg.two_sides hr hd (ε := 1) (.inr rfl) h₂.mem).mp h₂
  obtain ⟨hs,hp,hq⟩ := side_values hL σ
  rw [hs,hp,hq,MarkedAdditional.sgn_sign hσ]
  unfold positive indicator
  rcases hσ with rfl|rfl
  · norm_num [n₀,h₁,n₂]
  · norm_num [h₀,n₁,h₂]

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.positive_eq
