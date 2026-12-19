import FingerPlayCount

/-!
# Passage of one moving disk through a marked triple

The old sheets force the spatial component of a common tangent to
vanish. Injectivity of the solid differential on the moving disk
then forces the velocity in its coordinates to vanish. Nonzero
axial speed sets the common time component to zero as well.
-/
noncomputable section
open Set Function Filter Metric ChartMovie.Crossing
open scoped ContDiff Topology Manifold
namespace SphereQ.Finger.FilmOn

variable {u : U} {f : Map} {A : Film} (K : Data u f) (h : FilmOn K.toShape A)

include h

theorem old_tangent (t : ℝ) (i : Fin 3) (v : Patch) :
    (GP.tangent (K.play A) t (K.points i) v).2 =
      fderiv ℝ (f ∘ param (K.points i)) 0 v.2 := by
  let x := K.points i
  have h₁ := ((GP.trace_smooth (h.regular K).1 x).differentiable (by simp)
    (t,0)).hasFDerivAt.snd
  have h₂ := (((K.good.imm.1.comp (param_smooth x)).contDiff.differentiable
    (by simp) 0).hasFDerivAt).comp (t,(0:P)) (f:=Prod.snd) hasFDerivAt_snd
  have he := h.exterior K (K.points_outside i) t
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) v

theorem moving_tangent (hc : Passage A K.rim) (v : Patch)
    (hz : (GP.tangent (K.play A) (1/2) (K.foot 0) v).2 = 0) : v.1 = 0 := by
  let t : ℝ := 1/2
  let x := K.foot 0
  let a : Patch := (t,0)
  obtain ⟨β,hβ,h₀,_,he⟩ := interior (A:=A) K K.zero_mem t
  let g := fun z : Patch => (z.1,β z.2)
  let B := (ContinuousLinearMap.fst ℝ ℝ P).prod
      ((fderiv ℝ β 0).comp (ContinuousLinearMap.snd ℝ ℝ P))
  have hg : HasFDerivAt g B a :=
    hasFDerivAt_fst.prodMk
      ((hβ.differentiableAt (by simp)).hasFDerivAt.comp a hasFDerivAt_snd)
  have ha : g a = a := Prod.ext rfl h₀
  have h₁ := ((GP.trace_smooth (h.regular K).1 x).differentiable (by simp) a).hasFDerivAt.snd
  have hd := ((h.smooth t 0 K.zero_mem.le).differentiableAt (by simp)).hasFDerivAt
  have hC : HasFDerivAt (K.tube ∘ uncurry A)
      ((fderiv ℝ K.tube (A t 0)).comp (fderiv ℝ (uncurry A) a)) (g a) := by
    rw [ha]
    exact (K.smooth.differentiable (by simp) _).hasFDerivAt.comp a hd
  have h₂ := hC.comp a (f:=g) hg
  have hh := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) v
  have hr := K.rank (A t 0) (h.image t _ K.zero_mem.le)
  have hzero : fderiv ℝ (uncurry A) a (B v) = 0 := hr (hh.symm.trans (hz.trans (map_zero _).symm))
  obtain ⟨c,hn,hv⟩ := hc.speed
  have htime : c * v.1 = 0 := (hv (B v)).symm.trans (congrArg Prod.fst hzero)
  exact (mul_eq_zero.mp htime).resolve_left hn

theorem transverse (hc : Passage A K.rim) (w : World)
    (hw : ∀ i, ∃ v : Patch, GP.tangent (K.play A) (1/2) (K.four i) v = w) :
    w = 0 := by
  have h₂ : w.2 = 0 := by
    apply K.mark.transverse
    intro i
    obtain ⟨v,hv⟩ := hw i.castSucc
    rw [K.first_three] at hv
    exact ⟨v.2,(h.old_tangent K (1/2) i v).symm.trans (congrArg Prod.snd hv)⟩
  obtain ⟨v,hv⟩ := hw (Fin.last 3)
  rw [K.new_foot] at hv
  have ht := h.moving_tangent K hc v ((congrArg Prod.snd hv).trans h₂)
  exact Prod.ext ((congrArg Prod.fst hv).symm.trans
    ((GP.trace_time (h.regular K).1 _ _ _).trans ht)) h₂

theorem crossing (hc : Passage A K.rim) :
    MarkedTime.Crossing (K.play A) (1/2) (K.tube 0) K.four := by
  refine ⟨by norm_num,K.distinct,(K.central hc).2,fun _ => h.full K hc,
    fun _ _ _ _ => h.time_value K hc,h.transverse K hc⟩

theorem reciprocal (hc : Passage A K.rim) (hu : IsOpen u) {x z : Classes u}
    (hx : At u (K.plug (A 0)) x) (hz : At u (K.plug (A 1)) z) :
    Reciprocal u x z :=
  (h.crossing K hc).reciprocal (h.regular K) hu (h.inside K) hx hz

end SphereQ.Finger.FilmOn
end
#print axioms SphereQ.Finger.FilmOn.crossing
#print axioms SphereQ.Finger.FilmOn.reciprocal
