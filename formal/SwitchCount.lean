import SwitchBubble

/-!
# Eight genuine triples at each end

The relative-coordinate loci of MarkedTips are compared to actual
preimages on the one-plane model. At either end the axial sign e
is the only frame reflection.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK fine)
open MarkedRound (hits localTip localTip_iff ThreeAt threeOfFour)
open MarkedTips (sqLen tripleLocus triples123 triples124 triples234 triples314)

variable {L η e x y z : ℝ} {k : Signs}

def rel (L e : ℝ) (V : Pt) := framed L e V.1 V.2.1 V.2.2

def unrel (L e : ℝ) (X : Pt) : Pt := (e*(X.1-e*L),X.2)

theorem rel_left (L : ℝ) (ha : Sign e) : Function.LeftInverse (unrel L e) (rel L e) := by
  intro V
  simp [rel,framed,unrel,ha.mul]

theorem rel_right (L : ℝ) (ha : Sign e) : Function.RightInverse (unrel L e) (rel L e) := by
  intro X
  simp [rel,framed,unrel,ha.mul]

def inBall (L e : ℝ) (F : Plane → Pt) : Set Pt :=
  {X | distSq (e*L) X ≤ (L/3)^2 ∧ ThreeAt F X}

def modelLocus (hL : 0 < L) (he : widthOK L η) : Set Pt :=
  let G := localTip (bundle hL he)
  tripleLocus (G 0) (G 1) (G 2) (bubble L η)

theorem model_count (hL : 0 < L) (he : widthOK L η) : (modelLocus hL he).ncard = 8 :=
  MarkedRound.eight_with_bubble hL (fine he) (bubble_good hL he)

theorem count_equiv (hL : 0 < L) (he : widthOK L η) (hk : Good k) (ha : Sign e)
    (V : Pt) :
    V ∈ modelLocus hL he ↔
    rel L e V ∈ inBall L e (joined (bundle hL he) η k (e*L) 1) := by
  obtain ⟨x,y,z⟩ := V
  let D := bundle hL he
  let F := joined D η k (e*L) 1
  let X := framed L e x y z
  let B := sqLen x y z ≤ (L/3)^2
  let H := hits (labelAt L) F X
  have hi : ThreeAt F X ↔ threeOfFour H :=
    MarkedRound.three_iff (labelAt L) F X (fun _ _ => same_label D he hk (stage_end hL ha))
  have h0 : localTip D 0 x y z ↔ B ∧ H 0 := by
    rw [show D = MarkedRound.family hL (fine he) from rfl,localTip_iff]
    exact and_congr_right (fun h => (end_x hL he k ha h).symm)
  have h1 : localTip D 1 y z x ↔ B ∧ H 1 := by
    rw [show D = MarkedRound.family hL (fine he) from rfl,localTip_iff,
      show sqLen y z x = sqLen x y z by unfold sqLen; ring]
    exact and_congr_right (fun h => (end_y D he hk ha h).symm)
  have h2 : localTip D 2 z x y ↔ B ∧ H 2 := by
    rw [show D = MarkedRound.family hL (fine he) from rfl,localTip_iff,
      show sqLen z x y = sqLen x y z by unfold sqLen; ring]
    exact and_congr_right (fun h => (end_z D he hk ha h).symm)
  have h3 : B → (bubble L η x y z ↔ H 3) := fun h => (end_bubble D he hk ha h).symm
  have h4 : X ∈ inBall L e F ↔ B ∧ threeOfFour H := by
    change distSq (e*L) (framed L e x y z) ≤ _ ∧ ThreeAt F X ↔ _
    rw [framed_dist ha,hi]
  change (x,y,z) ∈ tripleLocus (localTip D 0) (localTip D 1) (localTip D 2) (bubble L η)
    ↔ X ∈ inBall L e F
  rw [h4]
  simp only [tripleLocus,triples123,triples124,triples234,triples314,Set.mem_union,
    Set.mem_ofPred_eq,h0,h1,h2,threeOfFour]
  by_cases hb : B
  · simp only [hb,true_and,h3 hb]
  · simp only [hb,false_and,or_self]

theorem eight (hL : 0 < L) (he : widthOK L η) (hk : Good k) (ha : Sign e) :
    (inBall L e (joined (bundle hL he) η k (e*L) 1)).ncard = 8 := by
  rw [← model_count hL he]
  symm
  refine Set.ncard_congr (fun V _ => rel L e V)
    (fun V h => (count_equiv hL he hk ha V).mp h)
    (fun _ _ _ _ h => (rel_left L ha).injective h) ?_
  intro X h
  exact ⟨unrel L e X, (count_equiv hL he hk ha _).mpr (by rwa [rel_right L ha]),rel_right L ha X⟩

end WallSwitch
end
