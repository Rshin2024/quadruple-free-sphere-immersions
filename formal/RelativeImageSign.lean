import RelativeUnparametrized

/-!
# Changing the parametrization of a rim

For the geometric obstruction we can even let the rim maps themselves
change. A coordinate change can now have either sign. Its sign is
constant on the open parameter disk. The triple signs change by a
single overall factor and disk four may reverse its two side labels.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

structure Signed (d : Set Plane) (f g : Plane → Pt) (r : Plane → Plane) (μ : ℝ) : Prop where
  bij : BijOn r d d
  values : ∀ q ∈ d, f q = g (r q)
  derivative : ∀ q ∈ d, fderiv ℝ f q = (fderiv ℝ g (r q)).comp (fderiv ℝ r q)
  sign : MarkedAdditional.Signs μ
  det : ∀ q ∈ d, sgn (fderiv ℝ r q).det = μ

variable {d : Set Plane} {f g : Plane → Pt} {r : Plane → Plane} {μ : ℝ}
  {R u : ℝ} {q : Plane}

theorem signed_on (hd : IsOpen d) (hc : IsPreconnected d) (hn : d.Nonempty)
    (hs : ContDiffOn ℝ ∞ r d) (hr : ∀ q ∈ d, Injective (fderiv ℝ r q)) :
    ∃ μ, MarkedAdditional.Signs μ ∧ ∀ q ∈ d, sgn (fderiv ℝ r q).det = μ := by
  let D := fun p => (fderiv ℝ r p).det
  have h₀ : ContinuousOn D d := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hs.continuousOn_fderiv_of_isOpen hd (by simp))
  have h₁ (p) (hp : p ∈ d) : D p ≠ 0 :=
    (jac_ne_iff (.refl ℝ Plane) r p).mpr (hr p hp)
  have h₂ {p s : Plane} (hp : p ∈ d) (hs : s ∈ d) (hl : D p ≤ 0) (hu : 0 ≤ D s) : False := by
    obtain ⟨w,hw,he⟩ := hc.intermediate_value hp hs h₀ (show (0:ℝ) ∈ Icc (D p) (D s) from ⟨hl,hu⟩)
    exact h₁ w hw he
  obtain ⟨p,hp⟩ := hn
  rcases (h₁ p hp).lt_or_gt with h|h
  · refine ⟨-1,.inl rfl,?_⟩
    intro q hq
    have h' : (fderiv ℝ r q).det < 0 := lt_of_not_ge (h₂ hp hq h.le)
    simp [sgn,h']
  exact ⟨1,.inr rfl,fun q hq => by
    have h' : 0 < (fderiv ℝ r q).det := lt_of_not_ge fun hq' => h₂ hq hp hq' h.le
    simp [sgn,h',h'.not_gt]⟩

theorem SameDisk.signed (H : SameDisk R u f g)
    (hf : Sheet (sphereBall R) (footprint R u) (closedFootprint R u) f)
    (hg : Disk R u g) (hu : |u| < R) :
    ∃ r μ, Signed (footprint R u) f g r μ := by
  let r := invFun g ∘ f
  have hm (p) (hp : p ∈ footprint R u) : r p ∈ footprint R u ∧ f p = g (r p) := by
    obtain ⟨q,hq,he⟩ := (show f p ∈ g '' footprint R u by
      rw [← H.interior hf hg];exact mem_image_of_mem _ hp)
    have hpq : r p = q := by
      rw [show r p = invFun g (f p) from rfl,← he]; exact leftInverse_invFun hg.inj _
    exact ⟨hpq.symm ▸ hq,he.symm.trans (congrArg g hpq.symm)⟩
  have hK (p) (hp : p ∈ closedFootprint R u) :
      r p ∈ closedFootprint R u ∧ f p = g (r p) := by
    obtain ⟨q,hq,he⟩ := (show f p ∈ g '' closedFootprint R u by
      rw [← H.images];exact mem_image_of_mem _ hp)
    have hpq : r p = q := by
      rw [show r p = invFun g (f p) from rfl,← he]; exact leftInverse_invFun hg.inj _
    exact ⟨hpq.symm ▸ hq,he.symm.trans (congrArg g hpq.symm)⟩
  have hc := continuous_read (r := r) hf.compact hf.on_closed hg.smooth.continuous hg.inj
    (fun _ hp => (hK _ hp).1) (fun _ hp => (hK _ hp).2)
  have he (p) (hp : p ∈ footprint R u) : f =ᶠ[𝓝 p] g ∘ r :=
    (hf.opened.eventually_mem hp).mono fun _ hz => (hm _ hz).2
  have hs (p) (hp : p ∈ footprint R u) : ContDiffAt ℝ ∞ r p :=
    smooth_read (hf.smooth.contDiffAt (hf.opened.mem_nhds hp)) hg.smooth.contDiffAt
      ((hc.mono hf.sub).continuousAt (hf.opened.mem_nhds hp)) (hg.rank _) (he p hp)
  have hd (p) (hp : p ∈ footprint R u) :
      fderiv ℝ f p = (fderiv ℝ g (r p)).comp (fderiv ℝ r p) := by
    rw [(he p hp).fderiv_eq,fderiv_comp _ (hg.smooth.differentiable (by simp) _)
      ((hs p hp).differentiableAt (by simp))]
  have hi (p) (hp : p ∈ footprint R u) : Injective (fderiv ℝ r p) := by
    intro v w h
    apply H.rank p hp
    rw [hd p hp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]
  have hb : IsPreconnected (footprint R u) := by
    rw [footprint_ball]; exact (convex_ball _ _).isPreconnected
  obtain ⟨μ,hμ,hμ'⟩ := signed_on hf.opened hb ⟨0,footprint_center hu⟩
    (fun p hp => (hs p hp).contDiffWithinAt) hi
  refine ⟨r,μ,⟨fun _ hp => (hm _ hp).1,?_,?_⟩,fun _ hp => (hm _ hp).2,hd,hμ,hμ'⟩
  · intro p hp q hq h
    exact H.embedded hp hq ((hm p hp).2.trans ((congrArg g h).trans (hm q hq).2.symm))
  intro q hq
  obtain ⟨p,hp,heq⟩ := (show g q ∈ f '' footprint R u by
    rw [H.interior hf hg]; exact mem_image_of_mem _ hq)
  exact ⟨p,hp,hg.inj ((hm p hp).2.symm.trans heq)⟩

theorem Signed.images (h : Signed d f g r μ) : f '' d = g '' d := by
  have he : EqOn f (g ∘ r) d := fun _ hq => h.values _ hq
  rw [he.image_eq,image_comp,h.bij.image_eq]

theorem Signed.nonzero (h : Signed d f g r μ) (hq : q ∈ d) : (fderiv ℝ r q).det ≠ 0 := by
  intro hz
  have he := h.det _ hq
  rw [hz,show sgn 0 = 0 by norm_num [sgn]] at he
  exact MarkedAdditional.sign_ne h.sign he.symm

theorem Signed.pairing_scale (h : Signed d f g r μ) (hq : q ∈ d) (v : Pt) :
    pairing (normal4 f q) v =
      (fderiv ℝ r q).det * pairing (normal4 g (r q)) v := by
  rw [normal4,h.derivative q hq,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,cross_comp,normal4]
  simp [pairing]
  ring

variable {B : Set Pt} {v x : Pt} {t ε : ℝ}

theorem Signed.bridge (h : Signed d f g r μ) (hq : q ∈ d) :
    Bridge B d f q v t ↔ Bridge B d g (r q) v t := by
  have hn : pairing (normal4 f q) v ≠ 0 ↔ pairing (normal4 g (r q)) v ≠ 0 := by
    rw [h.pairing_scale hq]
    simp [h.nonzero hq]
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

theorem Signed.indicator (h : Signed d f g r μ) :
    Relative.indicator B d f ε x = Relative.indicator B d g (μ*ε) x := by
  have hs (p) (hp : p ∈ d) (v) : sgn (pairing (normal4 f p) v) = ε ↔
      sgn (pairing (normal4 g (r p)) v) = μ*ε := by
    rw [h.pairing_scale hp,MarkedAdditional.product_sgn,h.det _ hp]
    rcases h.sign with h|h <;> simp [h]
    constructor <;> intro he <;> linarith
  have hi : Side B d f ε x ↔ Side B d g (μ*ε) x := by
    constructor
    · rintro ⟨p,v,s,H,h₁,h₂⟩
      have hp := H.source
      refine ⟨r p,v,s,(h.bridge hp).mp H,(hs _ hp v).mp h₁,?_⟩
      rwa [air,h.images,offset,h.values _ hp] at h₂
    rintro ⟨q,v,s,H,h₁,h₂⟩
    obtain ⟨p,hp,rfl⟩ := h.bij.surjOn H.source
    refine ⟨p,v,s,(h.bridge hp).mpr H,(hs _ hp v).mpr h₁,?_⟩
    rw [air,h.images,offset,h.values _ hp]
    exact h₂
  unfold Relative.indicator
  by_cases hx : Side B d f ε x
  · rw [if_pos hx,if_pos (hi.mp hx)]
  rw [if_neg hx,if_neg (hi.not.mp hx)]

end SphereQ.Relative.Model
end
