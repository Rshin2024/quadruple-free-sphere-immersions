import SwitchCount

/-!
# No exterior triples, including throughout the middle stages

Outside the moving insertion ball no two of the three returning fingers
meet. This covers all flares and all the seams, even when a tube meets
the wall. Thus the terminal count extends to the whole wall model.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)
open MarkedRound (hits ThreeAt threeOfFour)

variable {L η s τ e : ℝ} {i : Fin 3} {k : Signs} {p : Plane} {X : Pt}

theorem lateral_overlap (hL : 0 < L) (he : widthOK L η) {c : ℝ} (hc : Sign c)
    (hs : |s| ≤ L) (hp : ‖p‖ ≤ rim L) (hX : finger L η c 0 s p = X) (hy : |X.2.1| ≤ L/5) :
    distSq s X < (L/3)^2 := by
  let Z := straight L η c 0 p
  let Y := route L c s (slope L 0 s) Z
  obtain ⟨hu,hq,hv⟩ := straight_bounds hL he hc 0 hp
  have hY : X = place 0 Y := hX.symm
  have h₂ : |Y.2.1| ≤ L/5 := by
    rw [hY] at hy
    simpa [place,a,b] using hy
  have hq' : Z.2.1 ≤ 2*L := by
    by_contra! h
    have hF : Far L Y := route_far hL hc hs hu ⟨h.le,hq.2⟩ (slope L 0 s) Z.2.2
    linarith [hF.lower,(abs_le.mp h₂).2]
  have hR : Y = (Z.1 + slide L s Z.2.1,Z.2.1,Z.2.2) := by
    have h := route_near hL hc hs hu hq' (slope L 0 s) Z.2.2
    unfold Y
    simpa only [slope, show (0:Fin 3) ≠ 2 by decide,if_false,twist_zero] using h
  have hq₁ : |Z.2.1| ≤ L/5 := by rw [hR] at h₂; exact h₂
  have hz := straight_section hL he hc hp (i:=0) (show Z.2.1 ≤ 6*L by linarith)
  have hρ : 0 < L/100 := by positivity
  have hbound : Z.1^2 + Z.2.2^2 ≤ (L/100)^2 :=
    hz.2.trans_le (MarkedRound.rear_bound hρ ⟨he.1.le, by linarith [he.2]⟩ _)
  rw [hY,placed_sq,hR,slide_first hL (by linarith [(abs_le.mp hq₁).2])]
  simp only [distSq,add_sub_cancel_right]
  nlinarith only [hbound,sq_le_sq.mpr (hq₁.trans (le_abs_self _)),sq_pos_of_pos hL]

theorem lateral_width (hL : 0 < L) (he : widthOK L η) {c : ℝ} (hc : Sign c)
    (s : ℝ) (hp : ‖p‖ ≤ rim L) : |(finger L η c 1 s p).2.1| ≤ L/5 := by
  have h := (straight_bounds hL he hc 1 hp).2.2
  simpa [finger,travel,place,a,b] using h

variable (D : Family L)

theorem pair_interior (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (h : let H := hits (labelAt L) (joined D η k s τ) X
      (H 1 ∧ H 2) ∨ (H 1 ∧ H 3) ∨ (H 2 ∧ H 3)) :
    distSq s X < (L/3)^2 := by
  let H := hits (labelAt L) (joined D η k s τ) X
  have hb : H 3 → distSq s X < (L/3)^2 ∨ (0 < X.2.1 ∧ 0 < X.2.2) := by
    intro h3
    obtain ⟨p,hp,hx⟩ := (hit_finger D η k s τ 2 X).mp h3
    have ha := bubble_alt D.positive he (hk 2) hs.bound hp.le
    rw [hx] at ha
    exact ha.imp_left (fun hh => by nlinarith [sq_pos_of_pos D.positive])
  rcases h with ⟨h1,h2⟩|⟨h1,h3⟩|⟨h2,h3⟩
  · obtain ⟨p,hp,hx⟩ := (hit_finger D η k s τ 0 X).mp h1
    obtain ⟨q,hq,hy⟩ := (hit_finger D η k s τ 1 X).mp h2
    exact lateral_overlap D.positive he (hk 0) hs.bound hp.le hx
      (by rw [← hy]; exact lateral_width D.positive he (hk 1) s hq.le)
  · obtain ⟨p,hp,hx⟩ := (hit_finger D η k s τ 0 X).mp h1
    have hh := lateral_y D.positive he (hk 0) hs.bound hp.le
    rw [hx] at hh
    exact (hb h3).resolve_right (fun h' => h'.1.not_ge hh)
  · obtain ⟨p,hp,hx⟩ := (hit_finger D η k s τ 1 X).mp h2
    have hh := lateral_z D.positive he (hk 1) hs.bound hp.le
    rw [hx] at hh
    exact (hb h3).resolve_right (fun h' => h'.2.not_ge hh)

theorem triple_interior (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (h : ThreeAt (joined D η k s τ) X) : distSq s X < (L/3)^2 := by
  have hh := (MarkedRound.three_iff (labelAt L) _ X
    (fun _ _ => same_label D he hk hs)).mp h
  apply pair_interior D he hk hs
  rcases hh with (⟨_,h1,h2⟩|⟨_,h1,h3⟩)|(⟨h1,h2,_⟩|⟨h2,_,h3⟩)
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr (Or.inl ⟨h1,h3⟩)
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr (Or.inr ⟨h2,h3⟩)

theorem all_eight (hL : 0 < L) (he : widthOK L η) (hk : Good k) (ha : Sign e) :
    {X | ThreeAt (joined (bundle hL he) η k (e*L) 1) X}.ncard = 8 := by
  rw [← eight hL he hk ha]
  congr 1
  ext X
  exact ⟨fun h => ⟨(triple_interior _ he hk (stage_end hL ha) h).le,h⟩,fun h => h.2⟩

end WallSwitch
end
