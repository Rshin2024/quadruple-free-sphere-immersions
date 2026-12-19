import SwitchRealized

/-!
# The two sides of a single-sheet wall

A cube of radius 10L for the product norm is contained in the guaranteed
Euclidean wall chart of radius 20L. Each open half of this cube lies in
one chamber. We also exhibit explicit smaller Euclidean balls.
-/

noncomputable section
open Set Function Metric
open WallSwitch (Ambient Wall Sign origin distSq)
open scoped ContDiff Topology
namespace SphereQ.Access

variable {L r e : ℝ} {C : Ambient} {f : Map} {u : U} {x : S} {X Z : Y}

theorem cube_bound (hx : ‖X‖ ≤ 10*L) :
    distSq 0 X ≤ (20*L)^2 := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hx
  have h (v : ℝ) (hv : ‖v‖ ≤ 10*L) : v^2 ≤ (10*L)^2 := by
    rw [Real.norm_eq_abs] at hv
    exact sq_le_sq.mpr (hv.trans (le_abs_self _))
  simp only [distSq,sub_zero]
  nlinarith [h _ hx.1,h _ hx.2.1,h _ hx.2.2]

theorem wall_criterion (H : Wall f x u C L) (hx : ‖X‖ ≤ 10*L) :
    C.toWorld X ∈ range f ↔ X.1 = 0 := by
  have hb := cube_bound hx
  constructor
  · rintro ⟨y,hy⟩
    exact (H.unique X hb y hy).1
  · intro h
    refine ⟨WallSwitch.patch x (WallSwitch.transverse X),?_⟩
    rw [H.frame X hb,h,zero_smul,add_zero]

theorem side_free (H : Wall f x u C L) (hx : ‖X‖ ≤ 10*L) (he : 0 < e*X.1) :
    C.toWorld X ∈ u \ range f :=
  ⟨H.inside X (cube_bound hx), fun h =>
    he.ne' (by rw [(wall_criterion H hx).mp h,mul_zero])⟩

theorem same_side (H : Wall f x u C L) (hx : ‖X‖ ≤ 10*L) (hz : ‖Z‖ ≤ 10*L)
    (he : 0 < e*X.1) (he' : 0 < e*Z.1) : JoinedIn (u \ range f) (C.toWorld X) (C.toWorld Z) := by
  let g := fun t : ℝ => (1-t) • X + t • Z
  have hc : Continuous g := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  refine JoinedIn.ofLine (C.smooth.continuous.comp hc).continuousOn
    (by simp [g]) (by simp [g]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have h₁ := sub_nonneg.mpr ht.2
  have h₂ := ht.1
  apply side_free (X := g t) (e := e) H
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg h₁,norm_smul_of_nonneg h₂]
    nlinarith [mul_le_mul_of_nonneg_left hx h₁,mul_le_mul_of_nonneg_left hz h₂]
  · change 0 < e*((1-t)*X.1 + t*Z.1)
    rw [show e*((1-t)*X.1 + t*Z.1) = (1-t)*(e*X.1) + t*(e*Z.1) by ring]
    rcases h₂.eq_or_lt with ht|ht
    · rw [← ht]
      simpa using he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ he.le) (mul_pos ht he')

theorem origin_norm (s : ℝ) : ‖origin s‖ = |s| := by
  simp [origin,Prod.norm_def]

theorem signed_axis (he : Sign e) (hr : r ∈ Ioc (0 : ℝ) (10*L)) :
    ‖origin (e*r)‖ ≤ 10*L ∧ 0 < e*(origin (e*r)).1 := by
  rw [origin_norm,he.abs,abs_of_pos hr.1]
  exact ⟨hr.2,by change 0 < e*(e*r); rw [he.mul]; exact hr.1⟩

/-- The whole Euclidean ball of radius L/2 about the entry point
on the chosen side is available beyond the sphere of radius 4L. -/
theorem side_ball (H : Wall f x u C L) (he : Sign e)
    (hx : distSq 0 (X - origin (e*(5*L))) ≤ (L/2)^2) :
    C.toWorld X ∈ u \ range f ∧ (4*L)^2 < distSq 0 X ∧
      JoinedIn (u \ range f) (C.toWorld (origin (e*(5*L)))) (C.toWorld X) := by
  have hL := H.positive
  have h₀ := signed_axis he (r := 5*L) ⟨by linarith,by linarith⟩
  have hb := WallSwitch.norm_bound (half_pos hL) hx
  have hsize : ‖X‖ ≤ 10*L := by
    have ha := norm_add_le (X - origin (e*(5*L))) (origin (e*(5*L)))
    rw [sub_add_cancel,origin_norm,he.abs,abs_of_pos (show 0 < 5*L by linarith)] at ha
    linarith
  have hs : 4*L < e * X.1 := by
    have h₁ : |X.1 - e*(5*L)| ≤ L/2 := by
      rw [Prod.norm_def] at hb
      exact (le_max_left _ _).trans hb
    rcases he with rfl|rfl <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have he' : 0 < e*X.1 := by linarith
  refine ⟨side_free H hsize he',?_,same_side H h₀.1 hsize h₀.2 he'⟩
  have h := (sq_lt_sq₀ (by linarith : 0 ≤ 4*L) he'.le).mpr hs
  rw [mul_pow e,he.sq,one_mul] at h
  simp only [distSq,sub_zero]
  linarith [sq_nonneg X.2.1,sq_nonneg X.2.2]

end SphereQ.Access
end
#print axioms SphereQ.Access.side_ball
