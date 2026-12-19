import PassKit

/-!
# Clearance and separation of the four switch axes
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments.Pass
open Tubes (J Section Width)
open Sleeves (Straight Euclidean Port)
open WallSwitch (Sign Ambient Wall)

variable {u : U} {L e c η q : ℝ} {f : Map} {C : Ambient} {x : S}
    {k : WallSwitch.Signs} {i : Fin 3} {j : J} {p : P} {z : Section}

theorem stop_bounds (hL : 0 < L) (j : J) : L ≤ stop L j ∧ stop L j ≤ 7*L := by
  unfold stop
  split <;> constructor <;> linarith

theorem raw_axis (L e : ℝ) (k : WallSwitch.Signs) (j : J) (q : ℝ) :
    raw L e k j (q,0) = WallSwitch.axes L e k j q := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [raw_next]
    simp only [seed,PiLp.zero_apply,mul_zero]
    rfl

theorem axes_bound (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k)
    (hq : q ∈ Ioc (0:ℝ) (stop L j)) :
    WallSwitch.distSq 0 (WallSwitch.axes L e k j q) ≤ (12*L)^2 := by
  have h₀ := hq.1
  have h₁ := hq.2.trans (stop_bounds hL j).2
  cases j using Fin.cases with
  | zero =>
    change (e*(L-q)-0)^2 + (0:ℝ)^2 + 0^2 ≤ _
    rw [sub_zero,mul_pow,ha.sq]
    have ht : L-q ∈ Icc (-(6*L)) (6*L) := by constructor <;> linarith
    nlinarith [sq_le_sq' ht.1 ht.2]
  | succ i =>
    let Z := WallSwitch.route L (k i) (e*L) (WallSwitch.slope L i (e*L)) (0,q,0)
    change WallSwitch.distSq 0 (WallSwitch.place i Z) ≤ _
    rw [WallSwitch.placed_sq,WallSwitch.distSq,sub_zero]
    have hu : |(0:ℝ)| ≤ L/5 := by rw [abs_zero];linarith
    obtain ⟨hx,hy⟩ := WallSwitch.route_bound hL (hk i) (WallSwitch.stage_end hL ha).bound hu
      (show q ∈ Icc (-L) (7*L) from ⟨by linarith,h₁⟩) (WallSwitch.slope L i (e*L)) 0
    have h1 : Z.1^2 ≤ (8*L)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
    have h2 : Z.2.1^2 ≤ (8*L)^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
    rw [show Z.2.2 = 0 from rfl]
    nlinarith only [h1,h2,sq_nonneg L]

theorem axes_margin (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k)
    (hq : q ∈ Ioc (0:ℝ) (stop L j)) :
    q^2 = WallSwitch.distSq (e*L) (WallSwitch.axes L e k j q) ∨
      (L/3)^2 < WallSwitch.distSq (e*L) (WallSwitch.axes L e k j q) := by
  cases j using Fin.cases with
  | zero =>
    left
    change q^2 = (e*(L-q)-e*L)^2 + (0:ℝ)^2 + 0^2
    rw [← mul_sub,mul_pow,ha.sq];ring
  | succ i =>
    have hs := (WallSwitch.stage_end hL ha).bound
    have hq' : q ∈ Icc (0:ℝ) (7*L) := ⟨hq.1.le,hq.2.trans (stop_bounds hL _).2⟩
    rcases le_or_gt q (L/3) with h|h
    · left
      change q^2 = WallSwitch.distSq (e*L) (WallSwitch.travel L (k i) i (e*L) (0,q,0))
      have hx : WallSwitch.radialSq (0,q,0) ≤ (L/2)^2 := by
        simp only [WallSwitch.radialSq]; nlinarith [hq.1]
      rw [WallSwitch.travel_front hL (hk i) hs i hx,WallSwitch.front_sq]
      simp [WallSwitch.radialSq]
    exact Or.inr (lt_of_not_ge (fun h' => h.not_ge ((WallSwitch.core_cut hL (hk i) hs i hq').mp h')))

theorem local_distance (C : Ambient) (L : ℝ) (ha : Sign e) (Y : SphereQ.Y) :
    normSq ((room C L ha).toLocal Y) = WallSwitch.distSq (e*L) (C.toLocal Y) := by
  change normSq (WallSwitch.unrel L e (C.toLocal Y)) = _
  simp [WallSwitch.unrel,normSq,WallSwitch.distSq,mul_pow,ha.sq]

theorem reserved (H : Wall f x u C L) (ha : Sign e) (Y : SphereQ.Y)
    (hy : normSq Y ≤ (L/12)^2) : (room C L ha).toWorld Y ∈ u := by
  apply H.inside
  have h : WallSwitch.distSq (e*L) (WallSwitch.rel L e Y) ≤ (L/3)^2 :=
    (WallSwitch.framed_dist ha L Y.1 Y.2.1 Y.2.2).trans_le
      (hy.trans (by nlinarith [sq_nonneg L]))
  exact (WallSwitch.ball_in_chart ha h).trans (by nlinarith [sq_nonneg L])

theorem old_clear (H : Wall f x u C L) (ha : Sign e) (y : S) :
    (L/12)^2 < normSq ((room C L ha).toLocal (f y)) := by
  rw [local_distance]
  by_contra! h
  have hh := WallSwitch.ball_in_chart ha (h.trans
    (show (L/12)^2 ≤ (L/3)^2 by nlinarith [sq_nonneg L]))
  have h0 := (H.unique (C.toLocal (f y)) (hh.trans (by nlinarith [sq_nonneg L])) y
    (C.right _).symm).1
  rw [WallSwitch.distSq,h0,zero_sub,neg_sq,mul_pow,ha.sq] at h
  linarith only [h,sq_nonneg (C.toLocal (f y)).2.1,sq_nonneg (C.toLocal (f y)).2.2,
    sq_pos_of_pos H.positive]

theorem end_clear (C : Ambient) (x : S) (hL : 0 < L) (ha : Sign e)
    (hk : WallSwitch.Good k) (hq : q ∈ Icc (L/10) (stop L j)) :
    (L/12)^2 < normSq ((room C L ha).toLocal ((kit C x L ha k).tube j (q,0))) := by
  rw [local_distance]
  change _ < WallSwitch.distSq (e*L) (C.toLocal (C.toWorld (raw L e k j (q,0))))
  rw [C.left,raw_axis]
  rcases axes_margin hL ha hk (j:=j) (q:=q) ⟨by linarith [hq.1],hq.2⟩ with h|h
  · rw [← h]
    exact (sq_lt_sq₀ (by positivity) (by linarith [hq.1])).mpr (by linarith [hq.1])
  · nlinarith [sq_nonneg L]

theorem axis_ne (C : Ambient) (x : S) (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k)
    (z : Stations (stop L)) : (kit C x L ha k).axis z ≠ (kit C x L ha k).center := by
  rw [kit_center]
  change C.toWorld (raw L e k z.val.1 (z.val.2,0)) ≠ _
  rw [raw_axis]
  apply C.forward.inj.ne
  intro he
  have h := axes_margin hL ha hk (j:=z.val.1) z.property
  rw [he,show WallSwitch.distSq (e*L) (WallSwitch.origin (e*L)) = 0 by
    simp [WallSwitch.distSq,WallSwitch.origin]] at h
  rcases h with h|h
  · exact (sq_pos_of_pos z.property.1).ne h.symm
  · exact h.not_ge (sq_nonneg _)

theorem axis_injective (C : Ambient) (x : S) (hL : 0 < L) (ha : Sign e)
    (hk : WallSwitch.Good k) : Injective (kit C x L ha k).axis := by
  rintro ⟨⟨i,p⟩,hp⟩ ⟨⟨j,q⟩,hq⟩ he
  change C.toWorld (raw L e k i (p,0)) = C.toWorld (raw L e k j (q,0)) at he
  rw [raw_axis,raw_axis] at he
  exact Subtype.ext (WallSwitch.axes_injective hL ha hk
    (show p ∈ Ioc (0:ℝ) (7*L) from ⟨hp.1,hp.2.trans (stop_bounds hL i).2⟩)
    (show q ∈ Ioc (0:ℝ) (7*L) from ⟨hq.1,hq.2.trans (stop_bounds hL j).2⟩)
    (C.forward.inj he))

theorem axis_wall (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k)
    (z : Stations (stop L)) :
    (kit C x L ha k).axis z ∈ u ∧
    ∀ y y', f y = (kit C x L ha k).axis z → f y' = (kit C x L ha k).axis z → y = y' := by
  let X := WallSwitch.axes L e k z.val.1 z.val.2
  have hh : WallSwitch.distSq 0 X ≤ (20*L)^2 :=
    (axes_bound H.positive ha hk (j:=z.val.1) z.property).trans (by nlinarith [sq_nonneg L])
  have h : (kit C x L ha k).axis z = C.toWorld X := congrArg C.toWorld (raw_axis _ _ _ _ _)
  rw [h]
  exact ⟨H.inside _ hh,fun y y' h1 h2 =>
    (H.unique X hh y h1).2.trans (H.unique X hh y' h2).2.symm⟩

theorem compatible (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k) :
    Routing.Compatible f (kit C x L ha k).axis := by
  have hi := axis_injective C x H.positive ha hk
  exact ⟨fun z _ _ _ h _ _ h1 h2 _ => h ((axis_wall H ha hk z).2 _ _ h1 h2),
    fun _ _ _ h he _ => h (hi he.symm),fun _ _ _ h _ _ he _ => h (hi he.symm)⟩

end SphereQ.Attachments.Pass
end
