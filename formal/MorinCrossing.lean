import MorinFour

/-!
# A single transverse quadruple event

The four rows are first computed on the ruled model and then pulled
back by the inverse spatial derivative of its compactifying chart.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


open ChartMovie.Crossing

def rows : World →L[ℝ] Levels :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ![z.2.2.2-z.2.2.1-z.1,z.2.2.2+z.2.2.1-z.1,
      z.2.2.2+z.2.1+z.1,z.2.2.2-z.2.1+z.1]
    map_add' := by intro x y;ext i;fin_cases i <;> simp <;>ring
    map_smul' := by intro c x;ext i;fin_cases i <;> simp <;>ring }

theorem rows_injective : Injective rows := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,x,y,z⟩ h
  have h₀ : z-y-s = 0 := congrFun h 0
  have h₁ : z+y-s = 0 := congrFun h 1
  have h₂ : z+x+s = 0 := congrFun h 2
  have h₃ : z-x+s = 0 := congrFun h 3
  exact Prod.ext (show s = 0 by linarith) (Prod.ext (show x = 0 by linarith)
    (Prod.ext (show y = 0 by linarith) (show z = 0 by linarith)))

theorem rows_triples : SpatialTriples rows := by
  rintro i ⟨x,y,z⟩ h
  have h₀ (hi : 0 ≠ i) : z-y-0 = 0 := h 0 hi
  have h₁ (hi : 1 ≠ i) : z+y-0 = 0 := h 1 hi
  have h₂ (hi : 2 ≠ i) : z+x+0 = 0 := h 2 hi
  have h₃ (hi : 3 ≠ i) : z-x+0 = 0 := h 3 hi
  fin_cases i <;> simp at h₀ h₁ h₂ h₃ <;> ext <;> simp <;> linarith

theorem row_rule (i : Fin 4) (w : Y) (r : ℝ) :
    rows (r,ruledD (middlePoints i) w r) i = 0 := by
  have he (z : World) (i : Fin 4) : rows z i =
      ![z.2.2.2-z.2.2.1-z.1,z.2.2.2+z.2.2.1-z.1,
        z.2.2.2+z.2.1+z.1,z.2.2.2-z.2.1+z.1] i := rfl
  rw [he]
  fin_cases i <;> simp [middlePoints,ruledD] <;> ring

def decodeD := fderiv ℝ decode common

theorem decodeD_left : LeftInverse decodeD (fderiv ℝ wrap 0) := by
  have hd : ContDiffAt ℝ ∞ decode (wrap 0) :=
    undamp_smooth.contDiffAt.comp _ (unray_smooth _)
  have h := fderiv_comp 0 (hd.differentiableAt (by simp))
    (wrap_smooth.differentiable (by simp) 0)
  rw [show decode ∘ wrap = id from funext decode_wrap,fderiv_id] at h
  exact fun w => DFunLike.congr_fun h.symm w

theorem decodeD_inj : Injective decodeD := by
  have h : Surjective (fderiv ℝ wrap 0) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ wrap 0).toLinearMap)).mp (wrap_rank 0)
  exact (decodeD_left.rightInverse_of_surjective h).injective

def levels : World →L[ℝ] Levels := rows.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap decodeD)

theorem levels_inj : Injective levels := by
  intro x y h
  have he : (x.1,decodeD x.2) = (y.1,decodeD y.2) := rows_injective h
  exact Prod.ext (Prod.mk.inj he).1 (decodeD_inj (Prod.mk.inj he).2)

theorem levels_triples : SpatialTriples levels := by
  intro i v h
  exact decodeD_inj ((rows_triples i (decodeD v) h).trans (map_zero decodeD).symm)

theorem axis_tangent (i : Fin 4) (w : Patch) :
    levels (fderiv ℝ (traceMap (onPatch (based chart 0 common) (param (four i)))) 0 w) i = 0 := by
  let p := four i
  let c := fun t : ℝ => outward (param p (t • w.2))
  have hc : ContDiff ℝ ∞ c :=
    (outward_regular.1.comp (param_smooth p)).contDiff.comp (contDiff_id.smul contDiff_const)
  have h0 : c 0 = outward p := by simp [c]
  have hr : 0 < radiusSq (c 0) := by rw [h0];exact special_pos i
  have hc' := (cyl_smooth hr).comp 0 hc.contDiffAt
  let v := deriv (cyl ∘ c) 0
  have hv : HasDerivAt (cyl ∘ c) v 0 := (hc'.differentiableAt (by simp)).hasDerivAt
  have hq : HasDerivAt (fun t : ℝ => t*w.1) w.1 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul_const w.1).congr_deriv (one_mul _)
  have hd := ruled_deriv hv hq (zero_mul _)
  have hp : (cyl ∘ c) 0 = middlePoints i := by rw [comp_apply,h0,cyl_four]
  rw [hp] at hd
  have ht := (wrap_smooth.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by rw [zero_mul,hp];fin_cases i <;> norm_num [middlePoints,ruled] <;> rfl)
  let Z := traceMap (onPatch (based chart 0 common) (param p))
  have hz : ContDiff ℝ ∞ Z := by
    have h1 : Smooth (based chart 0 common) :=
      (smooth.retime (φ:=fun t => 0+t) (contDiff_const.add contDiff_id)).sub contMDiff_const
    exact contDiff_fst.prodMk (spatial_smooth h1 p)
  have hw : HasDerivAt (fun s : ℝ => s • w) w 0 :=
    ((hasDerivAt_id' 0).smul_const w).congr_deriv (one_smul _ _)
  have hh := (hz.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp)
  have hj : HasDerivAt (fun s : ℝ => Z (s • w))
      (w.1,fderiv ℝ wrap 0 (ruledD (middlePoints i) v w.1)) 0 := by
    apply (hq.prodMk (ht.sub_const common)).congr_of_eventuallyEq
    filter_upwards [(radius_smooth.continuous.comp hc.continuous).continuousAt.eventually
      (lt_mem_nhds hr)] with t h
    change (t*w.1,halfway (0+t*w.1) (c t) - common) = _
    rw [zero_add,halfway_eq _ h]
    rfl
  have he := hh.unique hj
  change levels (fderiv ℝ Z 0 w) i = _
  rw [he]
  change rows (w.1,decodeD (fderiv ℝ wrap 0 _)) i = _
  rw [decodeD_left]
  exact row_rule i v _

theorem crossing : Ordinary chart 0 common four levels := by
  refine ⟨four_injective,common_preimage,common_full,?_,axis_tangent,levels_inj,levels_triples⟩
  intro X hn p hi he
  exact hn (unique_multiple (p 0) (p 1) (p 2)
    (hi.ne (by decide : (0:Fin 4) ≠ 1)) (hi.ne (by decide : (0:Fin 4) ≠ 2))
    (hi.ne (by decide : (1:Fin 4) ≠ 2)) (he _) (he _) (he _))

end SphereQ.Morin
end
#print axioms SphereQ.Morin.crossing
