import Switch

/-!
# The insertion balls on the original sphere

Using the coordinate diffeomorphism, transfer the exact count to
preimages on the actual sphere. The two centers lie in the complement
on opposite sides of the original wall and are joined by a segment
crossing the surface only at the given single-sheet point.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open SphereQ (S U Map)
open ChartMovie (widthOK)
open MarkedRound (ThreeAt)

variable {L η e : ℝ} {k : Signs} {x : S} {f : Map} {u : U} {C : Ambient} {X : Pt}

theorem Wall.segment (H : Wall f x u C L) {s : ℝ} (hs : |s| ≤ L) :
    C.toWorld (origin s) = f x + s • normal (branch f x) 0 ∧
    C.toWorld (origin s) ∈ u ∧
    (C.toWorld (origin s) ∈ range f ↔ s = 0) := by
  have h : distSq 0 (origin s) ≤ (20*L)^2 := by
    have h' := sq_le_sq.mpr (hs.trans (le_abs_self _))
    simp only [distSq,origin,sub_zero]
    nlinarith
  refine ⟨?_,H.inside _ h,?_⟩
  · rw [H.frame _ h,show transverse (origin s) = 0 from
      (transverse_wall (0:Plane)),patch_zero]
    rfl
  constructor
  · rintro ⟨y,hy⟩
    exact (H.unique _ h y hy).1
  · rintro rfl
    exact ⟨x,H.center.symm⟩

theorem Wall.triple_iff (H : Wall f x u C L) (D : Family L) (η : ℝ) (k : Signs) (t : ℝ)
    (hx : distSq 0 X ≤ (12*L)^2) :
    ThreeAt (sphereMovie f C D η k t) (C.toWorld X) ↔ ThreeAt (movie D η k t) X := by
  constructor
  · rintro ⟨pts,hi,hh⟩
    have h (j : Fin 3) := H.fiber D η k t hx (hh j)
    refine ⟨code f C ∘ pts,?_,fun j => (h j).2⟩
    intro i j he
    apply hi
    exact (h i).1.trans ((congrArg (patch x) he).trans (h j).1.symm)
  rintro ⟨pts,hi,hh⟩
  refine ⟨patch x ∘ pts, (patch_injective x).comp hi,fun j => ?_⟩
  have hp : ‖pts j‖ ≤ 12*L := by
    by_contra! h
    have hj := hh j
    rw [outer D η k t (by linarith [D.positive])] at hj
    rw [← hj,wall_sq] at hx
    exact h.not_ge (le_of_sq_le_sq hx (by linarith [H.positive]))
  exact (H.graft_chart (movie D η k t) hp).trans (congrArg C.toWorld (hh j))

theorem ball_in_chart (ha : Sign e) (hX : distSq (e*L) X ≤ (L/3)^2) :
    distSq 0 X ≤ (12*L)^2 := by
  have hh : (e*L)^2 = L^2 := by rw [mul_pow,ha.sq,one_mul]
  simp only [distSq,sub_zero] at hX ⊢
  linarith only [hX,hh,sq_nonneg (X.1-2*(e*L)),sq_nonneg X.2.1,sq_nonneg X.2.2,sq_nonneg L]

theorem Wall.attach_iff (H : Wall f x u C L) (D : Family L) (η : ℝ) (k : Signs)
    (ha : Sign e) (hX : distSq (e*L) X ≤ (L/3)^2) :
    ThreeAt (attachment f C D η k e) (C.toWorld X) ↔
      ThreeAt (joined D η k (e*L) 1) X := by
  have h := H.triple_iff (X:=X) D η k
  rcases ha with rfl|rfl
  · have he := h 3 (ball_in_chart (Or.inl rfl : Sign (-1)) hX)
    unfold sphereMovie at he
    rw [end_map _ _ _ le_rfl] at he
    simpa only [attachment,neg_one_mul] using he
  · have he := h (-2) (ball_in_chart (Or.inr rfl : Sign 1) hX)
    unfold sphereMovie at he
    rw [start_map _ _ _ le_rfl] at he
    simpa only [attachment,one_mul] using he

theorem Wall.sphere_eight (H : Wall f x u C L) (he : widthOK L η) (hk : Good k) (ha : Sign e) :
    {Y | distSq (e*L) (C.toLocal Y) ≤ (L/3)^2 ∧
      ThreeAt (attachment f C (bundle H.positive he) η k e) Y}.ncard = 8 := by
  let D := bundle H.positive he
  rw [← eight H.positive he hk ha]
  symm
  refine Set.ncard_congr (fun X _ => C.toWorld X) ?_
    (fun _ _ _ _ h => C.forward.inj h) ?_
  · rintro X ⟨hx,ht⟩
    exact ⟨by rw [C.left]; exact hx,(H.attach_iff D η k ha hx).mpr ht⟩
  rintro Y ⟨hy,ht⟩
  exact ⟨C.toLocal Y,⟨hy,(H.attach_iff D η k ha hy).mp (by rwa [C.right])⟩,C.right Y⟩

end WallSwitch
end
#print axioms WallSwitch.Wall.sphere_eight
