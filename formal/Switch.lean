import SwitchCores

/-!
# Passage through a single sheet (Section 6)

The local source is one plane with three distinct return feet. The
change of chamber theorem applies the model to an actual sphere at any
point with a single preimage. All local entrance directions, signs,
multiplicities, seam equations and count statements use the same map.

The return tubes are obtained by bending solid cylinders by explicitly
invertible ambient shears. Their free cross-sections may deform away from
the rigid end collars. No global transport-independence theorem is used.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open SphereQ (S U Map)
open ChartMovie (widthOK)
open MarkedRound (ThreeAt hits)
open MarkedTips (sqLen)
open scoped Manifold

variable {L η e : ℝ} {k : Signs} {x : S} {f : Map} {u : U} {C : Ambient}

structure Endpoint (L η e : ℝ) (k : Signs) (F : Plane → Pt) : Prop where
  signs : ∀ j, normal F (sourcePoint L j) = poleSign e k j • inward L e j
  poles : (∀ j : Fin 3, F (sourcePoint L j.castSucc) = origin (e*L)) ∧
    F (sourcePoint L 3) = origin (e*L) + (L/10000) • inward L e 3
  frame : inward L e 0 = (e,0,0) ∧ inward L e 1 = (0,1,0) ∧ inward L e 2 = (0,0,1) ∧
    inward L e 3 = (-e / Real.sqrt 3,-1 / Real.sqrt 3,-1 / Real.sqrt 3)
  images : ∀ x y z, sqLen x y z ≤ (L/3)^2 →
    let H := hits (labelAt L) F (framed L e x y z)
    (H 0 ↔ ordinary L η x y z) ∧ (H 1 ↔ ordinary L η y z x) ∧
      (H 2 ↔ ordinary L η z x y) ∧ (H 3 ↔ bubble L η x y z)
  count : {X | ThreeAt F X}.ncard = 8
  count_ball : (inBall L e F).ncard = 8
  cores : InjOn (fun p : Fin 4 × ℝ => axes L e k p.1 p.2) {p | p.2 ∈ Ioc 0 (7*L)}
  returns : ∀ i q, q ∈ Icc (5*L) (7*L) →
    core L (k i) i (e*L) q = (k i*(7*L-q),site L i 0 0,site L i 0 1)

theorem endpoint (hL : 0 < L) (he : widthOK L η) (hk : Good k) (ha : Sign e) :
    Endpoint L η e k (joined (bundle hL he) η k (e*L) 1) :=
  ⟨signs_actual _ he hk ha,source_poles _ he hk ha,inward_frame hL ha,
    fun _ _ _ h => ⟨end_x hL he k ha h,end_y _ he hk ha h,end_z _ he hk ha h,
      end_bubble _ he hk ha h⟩,
    all_eight hL he hk ha,eight hL he hk ha,axes_injective hL ha hk,
    fun i _ h => core_end hL (hk i) i _ h⟩

structure LocalPassage (L η : ℝ) (k : Signs) (F : Movie) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => F z.1 z.2)
  rank : ∀ t p, Function.Injective (fderiv ℝ (F t) p)
  sheets : ∀ t p q, labelAt L p = labelAt L q → F t p = F t q → p = q
  avoids : ∀ t (p : Fin 4 → Plane), Function.Injective p → ∀ X, ¬ ∀ i, F t (p i) = X
  interior : ∀ t X, ThreeAt (F t) X → distSq (height L t) X < (L/3)^2
  fixed : ∀ t p, 8*L ≤ ‖p‖ → F t p = wall p
  small : ∀ t p, F t p ≠ wall p → ‖p‖ < 8*L ∧ distSq 0 (F t p) < (12*L)^2
  feet : ∀ t i p, ‖p‖ ≤ rim L → F t (site L i p) = finger L η (k i) i (height L t) p
  collars : ∀ t i p, ‖p‖ ∈ Icc (3*L/20) (rim L) → F t (site L i p) = wall (site L i p)
  marked : ∀ t, F t 0 = origin (height L t) ∧ normal (F t) 0 = (1,0,0)
  graph : ∀ t ∈ Icc (-1:ℝ) 2, ∀ p, ‖p‖ < 6*L →
    F t p = (height L t * standardCut (‖p‖^2/(L/10)^2),p 0,p 1)
  flat : ∃ t ∈ Icc (0:ℝ) 1, height L t = 0 ∧ ∀ p, ‖p‖ < 6*L → F t p = wall p
  start : ∀ t ≤ -2, Endpoint L η 1 k (F t)
  finish : ∀ t ≥ 3, Endpoint L η (-1) k (F t)
  change : negatives (-1) k = negatives 1 k + 1 ∧
    poleSign (-1) k 3 = poleSign 1 k 3 ∧ poleSign 1 k 3 = k 2

theorem local_passage (hL : 0 < L) (he : widthOK L η) (hk : Good k) :
    LocalPassage L η k (movie (bundle hL he) η k) := by
  let D := bundle hL he
  exact {
    smooth := smooth D he hk
    rank := rank D he hk
    sheets := fun t _ _ => same_label D he hk (clock hL t)
    avoids := avoids D he hk
    interior := fun t _ => triple_interior D he hk (clock hL t)
    fixed := fun t _ => outer D η k t
    small := fun t _ => support D he hk (clock hL t)
    feet := fun t i _ => disk_map D he hk (clock hL t) i
    collars := fun t i _ => collar D he hk (clock hL t) i
    marked := fun t => ⟨(marked D he hk (clock hL t)).1,ground_normal D he hk (clock hL t)⟩
    graph := fun _ ht _ hp => middle_graph D η k ht hp
    flat := flat_time D η k
    start := fun _ ht => by
      rw [start_map _ _ _ ht]
      simpa only [one_mul] using endpoint hL he hk (Or.inr rfl : Sign 1)
    finish := fun _ ht => by
      rw [end_map _ _ _ ht]
      simpa only [neg_one_mul] using endpoint hL he hk (Or.inl rfl : Sign (-1))
    change := sign_change k }

/-- The two sphere maps are actual parametrized attachments. This
statement leaves the choice of the wall, the sign assignment, and the
sufficiently small scale free. Taking u to be the complement of a point
gives the relative version. -/
theorem change_of_chamber (hf : SphereQ.Good u f) (hx : ∀ y, f y = f x → y = x)
    (hu : u ∈ 𝓝 (f x)) :
    ∃ C : Ambient, ∃ r > (0:ℝ), ∀ L ∈ Ioo (0:ℝ) r, ∃ H : Wall f x u C L,
      ∀ η, ∀ he : widthOK L η, ∀ k : Signs, Good k →
        let D := bundle H.positive he
        let M := movie D η k
        let G := sphereMovie f C D η k
        LocalPassage L η k M ∧ SphereQ.Allowed u G ∧
        (∀ t p, ‖p‖ ≤ 12*L → G t (patch x p) = C.toWorld (M t p)) ∧
        (∀ t y, (8*L)^2 ≤ distSq 0 (coords f C y) → G t y = f y) ∧
        (∀ t X, distSq 0 X ≤ (12*L)^2 → ∀ y, G t y = C.toWorld X →
          y = patch x (code f C y) ∧ M t (code f C y) = X) ∧
        SphereQ.Joined u (attachment f C D η k 1) (attachment f C D η k (-1)) := by
  obtain ⟨C,r,hr,h⟩ := wall_exists hf.imm hx hu
  refine ⟨C,r,hr,fun L hL => ⟨h L hL,fun η he k hk => ?_⟩⟩
  let H := h L hL
  let D := bundle H.positive he
  exact ⟨local_passage H.positive he hk,H.allowed D he hk hf,
    fun t _ hp => H.graft_chart (movie D η k t) hp,
    fun t _ hy => H.outside D η k t hy,fun t _ hX _ hy => H.fiber D η k t hX hy,
    H.passage D he hk hf⟩

end WallSwitch
end
#print axioms WallSwitch.local_passage
#print axioms WallSwitch.change_of_chamber
