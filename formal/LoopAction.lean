import LoopGP

/-!
# Affine time changes and moving linear changes in the target

The normal of the event is transported by the inverse of the full
space-time derivative. This includes the velocity of the target frame.
Its spatial part at a fixed time is the prescribed linear map.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open ChartMovie.Crossing

abbrev Change := ℝ → Y →L[ℝ] Y

def act (M : Change) (c d : ℝ) (F : Movie) : Movie :=
  fun t x => M t (F (c*t+d) x)

def timeMap (c : ℝ) : Patch →L[ℝ] Patch :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).prodMap (ContinuousLinearMap.id ℝ P)

def transform (M : Change) (c t : ℝ) (y : Y) (z : World) : World :=
  (c*z.1, M (t+c*z.1) (y+z.2)-M t y)

variable {M : Change} {c d t : ℝ} {y : Y} {F G : Movie}
  {p : Fin 4 → S} {A : World →L[ℝ] Levels}

theorem act_regular (hm : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    (c d : ℝ) (hr : Regular F) : Regular (act M c d F) := by
  have hs := hr.retime (φ:=fun t => c*t+d) ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact hs.post (v:=fun t => M t) ((hm.comp contDiff_fst).clm_apply contDiff_snd)
    (fun t x => by rw [(M t).fderiv];exact hi t)

theorem act_free (hi : Injective (M t)) :
    Free (act M c d F t) ↔ Free (F (c*t+d)) := by
  constructor
  · rintro h X p ⟨h1,h2⟩
    exact h (M t X) p ⟨h1,fun i => congrArg (M t) (h2 i)⟩
  rintro h X p ⟨h1,h2⟩
  exact h (F (c*t+d) (p 0)) p ⟨h1,fun i => hi ((h2 i).trans (h2 0).symm)⟩

theorem transform_smooth (h : ContDiff ℝ ∞ M) (c t : ℝ) (y : Y) :
    ContDiff ℝ ∞ (transform M c t y) :=
  (contDiff_const.mul contDiff_fst).prodMk
    (((h.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))).clm_apply
      (contDiff_const.add contDiff_snd)).sub contDiff_const)

theorem transform_first (h : ContDiff ℝ ∞ M) (c t : ℝ) (y : Y) (v : World) :
    (fderiv ℝ (transform M c t y) 0 v).1 = c*v.1 := by
  have hd := ((transform_smooth h c t y).differentiable (by simp) 0).hasFDerivAt.fst
  have he : (fun z : World => (transform M c t y z).1) = fun z => c*z.1 := rfl
  rw [he] at hd
  have h1 := (hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:World))).const_smul c
  exact DFunLike.congr_fun (hd.unique h1) v

theorem transform_space (h : ContDiff ℝ ∞ M) (c t : ℝ) (y v : Y) :
    fderiv ℝ (transform M c t y) 0 (0,v) = (0,M t v) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Y
  have hd := ((transform_smooth h c t y).differentiable (by simp) 0).hasFDerivAt.comp
    (0:Y) (f:=⇑i) i.hasFDerivAt
  have he : transform M c t y ∘ ⇑i = ⇑(i.comp (M t)) := by
    funext x
    simp [i,transform]
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (i.comp (M t)).hasFDerivAt) v

theorem transform_inj (h : ContDiff ℝ ∞ M) (hc : c ≠ 0) (hi : Injective (M t)) (y : Y) :
    Injective (fderiv ℝ (transform M c t y) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,v⟩ hv
  have h₁ : c*s = 0 := (transform_first h c t y (s,v)).symm.trans (congrArg Prod.fst hv)
  obtain rfl := (mul_eq_zero.mp h₁).resolve_left hc
  rw [transform_space h] at hv
  exact Prod.ext rfl (hi ((show M t v = 0 from congrArg Prod.snd hv).trans (map_zero _).symm))

theorem trace_transform (hm : ContDiff ℝ ∞ M) (hc : c ≠ 0) (hf : Regular F)
    (h : Ordinary F (c*t+d) y p A) (i : Fin 4) (v : Patch) :
    fderiv ℝ (traceMap (onPatch (based (act M c d F) t (M t y)) (param (p i)))) 0 v =
    fderiv ℝ (transform M c⁻¹ t y) 0
      (fderiv ℝ (traceMap (onPatch (based F (c*t+d) y) (param (p i)))) 0 (timeMap c v)) := by
  let Z := traceMap (onPatch (based F (c*t+d) y) (param (p i)))
  have hz : Z 0 = 0 := by simp [Z,traceMap,onPatch,based,h.value]
  have hs : ContDiff ℝ ∞ Z := contDiff_fst.prodMk (spatial_smooth (hf.based _ _).1 _)
  have he : traceMap (onPatch (based (act M c d F) t (M t y)) (param (p i))) =
      transform M c⁻¹ t y ∘ Z ∘ timeMap c := by
    funext z
    have ht : timeMap c z = (c*z.1,z.2) := Prod.ext (mul_comm _ _) rfl
    simp only [comp_apply,ht,transform,Z,traceMap,onPatch,based,act,inv_mul_cancel_left₀ hc,
      add_sub_cancel,show c*(t+z.1)+d = c*t+d+c*z.1 by ring]
  have hg := (transform_smooth hm c⁻¹ t y).differentiable (by simp) (Z (timeMap c 0))
  have hd := hs.differentiable (by simp) (timeMap c 0)
  rw [he,fderiv_comp (f:=Z ∘ ⇑(timeMap c)) _ hg (hd.comp 0 (timeMap c).differentiableAt),
    fderiv_comp _ hd (timeMap c).differentiableAt, (timeMap c).fderiv,
    comp_apply,map_zero,hz]
  rfl

theorem ordinary_act (hm : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    (hc : c ≠ 0) (hf : Regular F) (h : Ordinary F (c*t+d) y p A) :
    ∃ B, Ordinary (act M c d F) t (M t y) p B := by
  let Mlin := fderiv ℝ (transform M c⁻¹ t y) 0
  have hD : Injective Mlin := transform_inj hm (inv_ne_zero hc) (hi t) y
  have hs : Surjective Mlin :=
    (LinearMap.injective_iff_surjective (f:=Mlin.toLinearMap)).mp hD
  let E := (LinearEquiv.ofBijective Mlin.toLinearMap ⟨hD,hs⟩).toContinuousLinearEquiv
  let B := A.comp E.symm.toContinuousLinearMap
  have hb (v : World) : B (Mlin v) = A v := congrArg A (E.symm_apply_apply v)
  refine ⟨B,h.distinct,fun i => congrArg (M t) (h.value i),
    fun x hx => h.full x (hi t hx),?_,?_,h.independent.comp E.symm.injective,?_⟩
  · intro X hX q hq he
    have hne : F (c*t+d) (q 0) ≠ y := fun h' =>
      hX ((he 0).symm.trans (congrArg (M t) h'))
    exact h.other _ hne q hq (fun i => hi t ((he i).trans (he 0).symm))
  · intro i v
    rw [trace_transform hm hc hf h i v]
    exact (congrFun (hb _) i).trans (h.normal i _)
  intro i v hv
  have htime : (E.symm (0,v)).1 = 0 := by
    have he : Mlin (E.symm (0,v)) = (0,v) := E.apply_symm_apply _
    have h1 := transform_first hm c⁻¹ t y (E.symm (0,v))
    change (Mlin _).1 = _ at h1
    rw [he] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hc)
  have hz : E.symm (0,v) = 0 := by
    refine Prod.ext htime (h.triples i _ ?_)
    intro j hj
    have hq : (0,(E.symm (0,v)).2) = E.symm (0,v) := Prod.ext htime.symm rfl
    rw [hq]
    exact hv j hj
  exact (show v = 0 from congrArg Prod.snd (E.symm.injective (hz.trans (map_zero E.symm).symm)))

end SphereQ.Loops
end
