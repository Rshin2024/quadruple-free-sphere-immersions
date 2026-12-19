import RelativeReparam

/-!
# The coorientations under a positive source change

The normal of each of the four sheets scales by the positive source
Jacobian. This preserves the component detected by a transverse bridge
and the sign of the ordered determinant at each retained triple.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

theorem det_plane (A : Plane →L[ℝ] Plane) :
    A.det = A (basis 0) 0 * A (basis 1) 1 - A (basis 1) 0 * A (basis 0) 1 := by
  let E := PiLp.basisFun 2 ℝ (Fin 2)
  have he (i j) : LinearMap.toMatrix E E A.toLinearMap i j = A (basis j) i := by
    have hb : E j = basis j := by
      rw [PiLp.basisFun_apply]
      ext l
      simp [PiLp.single_apply,basis,eq_comm]
    rw [LinearMap.toMatrix_apply,hb,PiLp.basisFun_repr]
    rfl
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix E,Matrix.det_fin_two,he,he,he,he]

theorem plane_expand (A : Plane →L[ℝ] Pt) (p : Plane) :
    A p = p 0 • A (basis 0) + p 1 • A (basis 1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext i; fin_cases i <;> simp [basis]

theorem cross_comp (A : Plane →L[ℝ] Pt) (D : Plane →L[ℝ] Plane) :
    MarkedLabels.cross (A (D (basis 0))) (A (D (basis 1))) =
      D.det • MarkedLabels.cross (A (basis 0)) (A (basis 1)) := by
  rw [plane_expand A (D (basis 0)),plane_expand A (D (basis 1)),det_plane]
  ext <;> simp [MarkedLabels.cross] <;> ring

theorem cross_swap (x y : Pt) : MarkedLabels.cross y x = -MarkedLabels.cross x y := by
  ext <;> simp [MarkedLabels.cross] <;> ring

theorem orient_comp (i : Fin 3) (A : Plane →L[ℝ] Pt) (D : Plane →L[ℝ] Plane) :
    orient i (A (D (basis 0))) (A (D (basis 1))) =
      D.det • orient i (A (basis 0)) (A (basis 1)) := by
  unfold orient
  split
  · rw [cross_swap _ (A (D (basis 1))),cross_swap _ (A (basis 1)),cross_comp,smul_neg]
  exact cross_comp _ _

variable {d : Set Plane} {f g : Plane → Pt} {r : Plane → Plane} {q : Plane}
  {B : Set Pt} {v x : Pt} {ε t : ℝ}

theorem Positive.images (h : Positive d f g r) : f '' d = g '' d := by
  have he : EqOn f (g ∘ r) d := fun _ hq => h.values _ hq
  rw [he.image_eq,image_comp,h.bij.image_eq]

theorem Positive.normal_scale (h : Positive d f g r) (hq : q ∈ d) :
    normal4 f q = (fderiv ℝ r q).det • normal4 g (r q) := by
  rw [normal4,h.derivative q hq,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,cross_comp]
  rfl

theorem Positive.pairing_scale (h : Positive d f g r) (hq : q ∈ d) (v : Pt) :
    pairing (normal4 f q) v =
      (fderiv ℝ r q).det * pairing (normal4 g (r q)) v := by
  rw [h.normal_scale hq]
  simp [pairing]
  ring

theorem Positive.bridge (h : Positive d f g r) (hq : q ∈ d) :
    Bridge B d f q v t ↔ Bridge B d g (r q) v t := by
  have hn : pairing (normal4 f q) v ≠ 0 ↔ pairing (normal4 g (r q)) v ≠ 0 := by
    rw [h.pairing_scale hq]
    simp [(h.det q hq).ne']
  have he (s) : offset f q v s = offset g (r q) v s := by rw [offset,offset,h.values _ hq]
  constructor
  · intro H
    refine ⟨h.bij.1 hq,hn.mp H.transverse,H.pos,fun s hs => (he s) ▸ H.inside _ hs,?_⟩
    intro p hp s hs hz
    obtain ⟨u,hu,rfl⟩ := h.bij.surjOn hp
    obtain ⟨h₁,h₂⟩ := H.unique u hu s hs ((h.values _ hu).trans (hz.trans (he _).symm))
    exact ⟨congrArg r h₁,h₂⟩
  intro H
  refine ⟨hq,hn.mpr H.transverse,H.pos,fun s hs => (he s).symm ▸ H.inside _ hs,?_⟩
  intro p hp s hs hz
  obtain ⟨h₁,h₂⟩ := H.unique _ (h.bij.1 hp) s hs
    (((h.values p hp).symm.trans hz).trans (he _))
  exact ⟨h.bij.injOn hp hq h₁,h₂⟩

theorem Positive.side (h : Positive d f g r) : Side B d f ε x ↔ Side B d g ε x := by
  constructor
  · rintro ⟨q,v,t,H,h₁,h₂⟩
    have hq := H.source
    refine ⟨r q,v,t,(h.bridge hq).mp H,?_,?_⟩
    · rwa [h.pairing_scale hq,sgn_mul_pos (h.det q hq)] at h₁
    rwa [air,h.images,offset,h.values _ hq] at h₂
  rintro ⟨q,v,t,H,h₁,h₂⟩
  obtain ⟨p,hp,rfl⟩ := h.bij.surjOn H.source
  refine ⟨p,v,t,(h.bridge hp).mpr H,?_,?_⟩
  · rw [h.pairing_scale hp,sgn_mul_pos (h.det p hp),h₁]
  rw [air,h.images,offset,h.values _ hp]
  exact h₂

theorem Positive.indicator (h : Positive d f g r) :
    Relative.indicator B d f ε x = Relative.indicator B d g ε x := by
  unfold Relative.indicator
  by_cases hs : Side B d f ε x
  · rw [if_pos hs,if_pos (h.side.mp hs)]
  rw [if_neg hs,if_neg (h.side.not.mp hs)]

def change3 (r : Fin 3 → Plane → Plane) (p : TripleSource) : TripleSource := fun i => r i (p i)

variable {d₃ : Supports} {f₃ g₃ : TripleMap} {r₃ : Fin 3 → Plane → Plane}
  {p : TripleSource}

theorem det_change (h : ∀ i, Positive (d₃ i) (f₃ i) (g₃ i) (r₃ i))
    (hp : p ∈ places d₃) (c : Fin 3 → ℝ) :
    (ordered f₃ c p).det =
      (∏ i, (fderiv ℝ (r₃ i) (p i)).det) * (ordered g₃ c (change3 r₃ p)).det := by
  let v := fun i => (fderiv ℝ (r₃ i) (p i)).det
  have hn (i) : normal f₃ i (p i) = v i • normal g₃ i (change3 r₃ p i) := by
    rw [normal,(h i).derivative _ (hp i),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,orient_comp]
    rfl
  have he : ordered f₃ c p =
      Matrix.of (fun i j => v i * ordered g₃ c (change3 r₃ p) i j) := by
    simp only [ordered,rows,hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [he,Matrix.det_mul_column]

theorem sign_change (h : ∀ i, Positive (d₃ i) (f₃ i) (g₃ i) (r₃ i))
    (hp : p ∈ places d₃) (c : Fin 3 → ℝ) :
    sgn (ordered f₃ c p).det = sgn (ordered g₃ c (change3 r₃ p)).det := by
  rw [det_change h hp]
  exact sgn_mul_pos (Finset.prod_pos (fun i _ => (h i).det _ (hp i))) _

end SphereQ.Relative
end
