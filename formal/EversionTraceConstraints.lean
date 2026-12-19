import EversionTraceData

/-!
# The two norm equations and the two height constraints

At a pair of distinct unit vectors, the chord has nonzero dot
product with either endpoint. When its projection vanishes, it is
available to correct either norm equation without affecting the
prescribed projection velocity.
-/
noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SphereQ.Trace

theorem ν_deriv (x v : V) : fderiv ℝ ν x v = 2 * ⟪x,v⟫ := by
  have hd := ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.sub_const 1).fderiv
  rw [show fderiv ℝ ν x = _ from hd]
  simp [innerSL_apply_apply,two_mul]

theorem ν_onto {x : V} (hx : ν x = 0) : Surjective (fderiv ℝ ν x) := by
  intro r
  refine ⟨(r/2) • x,?_⟩
  rw [ν_deriv,real_inner_smul_right,real_inner_self_eq_norm_sq,ν_zero.mp hx]
  ring

theorem norms_deriv (a v : E) :
    fderiv ℝ norms a v = (2 * ⟪a.2.1,v.2.1⟫,2 * ⟪a.2.2,v.2.2⟫) := by
  have hi := hasFDerivAt_id (𝕜:=ℝ) a
  have hn := ν_smooth.differentiable (by simp)
  have hd := ((hn _).hasFDerivAt.comp a hi.snd.fst).prodMk
    ((hn _).hasFDerivAt.comp a hi.snd.snd)
  rw [show fderiv ℝ norms a = _ from hd.fderiv]
  exact Prod.ext (ν_deriv _ _) (ν_deriv _ _)

variable {a : E}

theorem norms_onto (ha : norms a = 0) : Surjective (fderiv ℝ norms a) := by
  rintro ⟨r,s⟩
  obtain ⟨v,hv⟩ := ν_onto (x:=a.2.1) (congrArg Prod.fst ha) r
  obtain ⟨w,hw⟩ := ν_onto (x:=a.2.2) (congrArg Prod.snd ha) s
  refine ⟨(0,v,w),?_⟩
  rw [norms_deriv,← ν_deriv,← ν_deriv,hv,hw]

theorem chord_left {x y : V} (hx : ν x = 0) (hy : ν y = 0) (hne : x ≠ y) :
    ⟪x,x-y⟫ ≠ 0 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,ν_zero.mp hx,one_pow,sub_ne_zero]
  exact Ne.symm (mt (inner_eq_one_iff_of_norm_eq_one (𝕜:=ℝ)
    (ν_zero.mp hx) (ν_zero.mp hy)).mp hne)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

def projected (P : V →L[ℝ] C) (a : E) := (norms a,P (chord a))

theorem projected_smooth (P : V →L[ℝ] C) : ContDiff ℝ ∞ (projected P) :=
  norms_smooth.prodMk (P.comp chord).contDiff

theorem projected_onto {P : V →L[ℝ] C} (hp : Surjective P) (hne : a.2.1 ≠ a.2.2)
    (ha : norms a = 0) (hz : P (chord a) = 0) :
    Surjective (fderiv ℝ (projected P) a) := by
  have hx : ν a.2.1 = 0 := congrArg Prod.fst ha
  have hy : ν a.2.2 = 0 := congrArg Prod.snd ha
  have hq : ⟪a.2.1,chord a⟫ ≠ 0 := chord_left hx hy hne
  have hr : ⟪a.2.2,chord a⟫ ≠ 0 := by
    rw [show chord a = -(a.2.2-a.2.1) from (neg_sub _ _).symm,inner_neg_right]
    exact neg_ne_zero.mpr (chord_left hy hx hne.symm)
  have hd := ((norms_smooth.differentiable (by simp) a).hasFDerivAt.prodMk
    (P.comp chord).hasFDerivAt).fderiv
  rw [show fderiv ℝ (projected P) a = _ from hd]
  rintro ⟨⟨r,s⟩,c⟩
  obtain ⟨v,hv⟩ := hp c
  let u := (r/2 - ⟪a.2.1,v⟫)/⟪a.2.1,chord a⟫
  let w := (s/2)/⟪a.2.2,chord a⟫
  refine ⟨(0,v+u • chord a,w • chord a),?_⟩
  rw [ContinuousLinearMap.prod_apply,norms_deriv]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change 2 * ⟪a.2.1,v+u • chord a⟫ = r
    rw [inner_add_right,real_inner_smul_right,show u * _ = _ from div_mul_cancel₀ _ hq]
    ring
  · change 2 * ⟪a.2.2,w • chord a⟫ = s
    rw [real_inner_smul_right,show w * _ = _ from div_mul_cancel₀ _ hr]
    ring
  · change P (v+u • chord a-w • chord a) = c
    rw [map_sub,map_add,map_smul,map_smul,hz,hv,smul_zero,smul_zero,add_zero,sub_zero]

theorem component_onto (i : Fin 3) : Surjective (component i) := by
  intro r
  exact ⟨EuclideanSpace.single i r,by simp [component]⟩

theorem pairProjection_onto : Surjective ((component 0).prod (component 1)) := by
  rintro ⟨r,s⟩
  exact ⟨WithLp.toLp 2 ![r,s,0],rfl⟩

def constraints (b : Three) := (projected (component 0) b.1,ν b.2)

theorem constraints_smooth : ContDiff ℝ ∞ constraints :=
  ((projected_smooth _).comp contDiff_fst).prodMk (ν_smooth.comp contDiff_snd)

theorem constraints_onto {b : Three} (hb : b ∈ space₃) (he : constraints b = 0) :
    Surjective (fderiv ℝ constraints b) := by
  have hz : projected (component 0) b.1 = 0 := congrArg Prod.fst he
  have hp := projected_onto (a:=b.1) (component_onto 0) hb.1.2.2.2
    (congrArg Prod.fst hz) (congrArg Prod.snd hz)
  have hn := ν_onto (x:=b.2) (congrArg Prod.snd he)
  have hd := (((projected_smooth (component 0)).differentiable (by simp) b.1).hasFDerivAt.comp b
    (hasFDerivAt_fst)).prodMk (((ν_smooth.differentiable (by simp) b.2).hasFDerivAt).comp b
      hasFDerivAt_snd)
  rw [show fderiv ℝ constraints b = _ from hd.fderiv]
  rintro ⟨p,q⟩
  obtain ⟨u,hu⟩ := hp p
  obtain ⟨v,hv⟩ := hn q
  exact ⟨(u,v),Prod.ext hu hv⟩

end SphereQ.Trace
end
#print axioms SphereQ.Trace.constraints_onto
