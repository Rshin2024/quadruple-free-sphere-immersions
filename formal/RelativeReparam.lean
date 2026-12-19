import RelativeOrientation

/-!
# Recovering a positive source change from equality of images

A new regular parametrization of an embedded disk with identical
image and boundary positions is obtained from the old one by a
positive coordinate change. We construct it on the closed disk via
compactness, prove smoothness by a local projection to the tangent
plane, and determine the determinant by the signed zero count.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

structure Positive (d : Set Plane) (f g : Plane → Pt) (r : Plane → Plane) : Prop where
  bij : BijOn r d d
  values : ∀ q ∈ d, f q = g (r q)
  derivative : ∀ q ∈ d, fderiv ℝ f q = (fderiv ℝ g (r q)).comp (fderiv ℝ r q)
  det : ∀ q ∈ d, 0 < (fderiv ℝ r q).det

variable {B : Set Pt} {d k : Set Plane} {f g : Plane → Pt} {r : Plane → Plane} {q : Plane}

theorem smooth_read (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g (r q))
    (hR : ContinuousAt r q) (hi : Injective (fderiv ℝ g (r q)))
    (he : f =ᶠ[𝓝 q] g ∘ r) : ContDiffAt ℝ ∞ r q := by
  obtain ⟨P',hP⟩ := (fderiv ℝ g (r q)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := P'.toContinuousLinearMap
  let I := ContinuousLinearEquiv.refl ℝ Plane
  have hs : ContDiffAt ℝ ∞ (P ∘ g) (r q) := P.contDiff.contDiffAt.comp _ hg
  have hd : HasFDerivAt (P ∘ g) I.toContinuousLinearMap (r q) := by
    apply (P.hasFDerivAt.comp _ (hg.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hP v
  let T := hs.toOpenPartialHomeomorph _ hd (by simp)
  have hx : r q ∈ T.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hin : ContDiffAt ℝ ∞ T.symm (T (r q)) :=
    T.contDiffAt_symm (T.map_source hx) (f₀' := I) (by rw [T.left_inv hx];exact hd)
      (by rw [T.left_inv hx];exact hs)
  have hc : ContDiffAt ℝ ∞ (T ∘ r) q :=
    P.contDiff.contDiffAt.comp q (hf.congr_of_eventuallyEq he.symm)
  apply (hin.comp q hc).congr_of_eventuallyEq
  filter_upwards [hR.eventually_mem (T.open_source.mem_nhds hx)] with z hz
  exact (T.left_inv hz).symm

theorem continuous_read (hk : IsCompact k) (hc : ContinuousOn f k)
    (hg : Continuous g) (hi : Injective g) (hr : MapsTo r k k) (he : EqOn f (g ∘ r) k) :
    ContinuousOn r k := by
  let : CompactSpace k := isCompact_iff_compactSpace.mp hk
  let G := fun p : k => g p.val
  have hG : Topology.IsEmbedding G :=
    ((hg.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding
  let R := fun p : k => (⟨r p.val,hr p.property⟩ : k)
  have hR : Continuous R := by
    rw [hG.continuous_iff]
    apply (continuousOn_iff_continuous_domRestrict.mp hc).congr
    intro p
    exact he p.property
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hR)

theorem Sheet.reparametrize (hs : Sheet B d k f) (hi : InjOn f d)
    (hr : ∀ q ∈ d, Injective (fderiv ℝ f q))
    (hg : ContDiff ℝ ∞ g) (hj : Injective g) (hk : ∀ p, Injective (fderiv ℝ g p))
    (hb : EqOn f g (k \ d)) (ha : f '' d = g '' d) :
    ∃ r, Positive d f g r := by
  let r := invFun g ∘ f
  have hb' : EqOn r id (k \ d) := by
    intro x hx
    change invFun g (f x) = x
    rw [hb hx]
    exact leftInverse_invFun hj x
  have hm (x) (hx : x ∈ d) : r x ∈ d ∧ f x = g (r x) := by
    have hu : f x ∈ g '' d := ha ▸ mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := hu
    have hxy : r x = y := by
      rw [show r x = invFun g (f x) from rfl,← he]
      exact leftInverse_invFun hj _
    exact ⟨hxy.symm ▸ hy,he.symm.trans (congrArg g hxy.symm)⟩
  have hK : MapsTo r k k := by
    intro x hx
    by_cases hx' : x ∈ d
    · exact hs.sub (hm x hx').1
    exact (hb' (show x ∈ k \ d from ⟨hx,hx'⟩)).symm ▸ hx
  have he : EqOn f (g ∘ r) k := by
    intro x hx
    by_cases hx' : x ∈ d
    · exact (hm x hx').2
    have hh : x ∈ k \ d := ⟨hx,hx'⟩
    rw [hb hh,comp_apply,hb' hh,id_eq]
  have hb₀ : BijOn r d d := by
    refine ⟨fun x hx => (hm x hx).1,?_,?_⟩
    · intro x hx y hy h
      exact hi hx hy ((hm x hx).2.trans ((congrArg g h).trans (hm y hy).2.symm))
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (show g y ∈ f '' d by rw [ha];exact mem_image_of_mem _ hy)
    exact ⟨x,hx,hj ((hm x hx).2.symm.trans hxy)⟩
  have hc := continuous_read hs.compact hs.on_closed hg.continuous hj hK he
  have hE (q) (hq : q ∈ d) : f =ᶠ[𝓝 q] g ∘ r :=
    (hs.opened.eventually_mem hq).mono fun _ hx => he (hs.sub hx)
  have hR (q) (hq : q ∈ d) : ContDiffAt ℝ ∞ r q :=
    smooth_read (hs.smooth.contDiffAt (hs.opened.mem_nhds hq)) hg.contDiffAt
      ((hc.mono hs.sub).continuousAt (hs.opened.mem_nhds hq)) (hk _) (hE q hq)
  have hd (q) (hq : q ∈ d) : fderiv ℝ f q = (fderiv ℝ g (r q)).comp (fderiv ℝ r q) := by
    rw [(hE q hq).fderiv_eq,fderiv_comp _ (hg.differentiable (by simp) _)
      ((hR q hq).differentiableAt (by simp))]
  refine ⟨r,hb₀,fun x hx => (hm x hx).2,hd,?_⟩
  intro x hx
  refine positive_jac hs.opened hs.compact hs.sub (fun y hy => (hR y hy).contDiffWithinAt)
    hc hb' hb₀.2.1 hb₀.1 hx ?_
  intro u v heq
  apply hr x hx
  rw [hd x hx,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,heq]

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Sheet.reparametrize
