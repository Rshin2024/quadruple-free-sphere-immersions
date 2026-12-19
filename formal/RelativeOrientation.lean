import RelativeGerms

/-!
# A disk reparametrization fixing its rim preserves orientation

At any image point use the signed zero count for the straight
interpolation from the identity to the reparametrization. The
interpolation may fail to be locally one-to-one at interior times.
There is no boundary zero because the rim is fixed.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

def hom (r : Plane → Plane) (q : Plane) (z : Params) :=
  z.1 + z.2 • (r z.1 - z.1) - q

variable {d k : Set Plane} {r : Plane → Plane} {q : Plane}

theorem hom_zero (r : Plane → Plane) (q : Plane) :
    slice (hom r q) 0 = fun p => p - q := by funext p; simp [hom,slice]

theorem hom_one (r : Plane → Plane) (q : Plane) :
    slice (hom r q) 1 = fun p => r p - q := by funext p; simp [hom,slice]

theorem hom_compact (hk : IsCompact k) (hdk : d ⊆ k)
    (hc : ContinuousOn r k) (hb : EqOn r id (k \ d)) (hq : q ∈ d) :
    IsCompact (tracer (d ×ˢ univ) (hom r q)) := by
  have ht : IsCompact (k ×ˢ time) := hk.prod isCompact_Icc
  have hm : ContinuousOn (hom r q) (k ×ˢ time) :=
    (continuousOn_fst.add (continuousOn_snd.smul
      ((hc.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_fst))).sub continuousOn_const
  have he : tracer (d ×ˢ univ) (hom r q) = (k ×ˢ time) ∩ hom r q ⁻¹' {0} := by
    ext z
    constructor
    · exact fun h => ⟨⟨hdk h.1.1,h.2.2⟩,h.2.1⟩
    rintro ⟨⟨hz,ht'⟩,he⟩
    refine ⟨⟨?_,mem_univ _⟩,he,ht'⟩
    by_contra hn
    have h : z.1 = q := by
      have he' := show hom r q z = 0 from he
      simpa [hom,hb (show z.1 ∈ k \ d from ⟨hz,hn⟩),sub_eq_zero] using he'
    exact hn (h.symm ▸ hq)
  rw [he]
  exact ht.of_isClosed_subset (hm.preimage_isClosed_of_isClosed ht.isClosed isClosed_singleton)
    inter_subset_left

theorem positive_jac (hd : IsOpen d) (hk : IsCompact k) (hdk : d ⊆ k)
    (hs : ContDiffOn ℝ ∞ r d) (hc : ContinuousOn r k) (hb : EqOn r id (k \ d))
    (hi : InjOn r d) (hm : MapsTo r d d)
    (hq : q ∈ d) (hr : Injective (fderiv ℝ r q)) :
    0 < (fderiv ℝ r q).det := by
  have hf : ContDiffOn ℝ ∞ (hom r (r q)) (d ×ˢ univ) :=
    (contDiffOn_fst.add (contDiffOn_snd.smul
      ((hs.comp contDiffOn_fst (fun _ h => h.1)).sub contDiffOn_fst))).sub contDiffOn_const
  let e := ContinuousLinearEquiv.refl ℝ Plane
  have h₀ : jac e (slice (hom r (r q)) 0) (r q) = 1 := by
    have hf₀ : HasFDerivAt (fun p => p - r q) (ContinuousLinearMap.id ℝ Plane) (r q) :=
      (hasFDerivAt_id (r q)).sub_const (r q)
    rw [hom_zero,jac,hf₀.fderiv]
    exact LinearMap.det_id
  have hd' := (hs.contDiffAt (hd.mem_nhds hq)).differentiableAt (by simp)
  have h₁ : jac e (slice (hom r (r q)) 1) q = (fderiv ℝ r q).det := by
    rw [hom_one,jac,(hd'.hasFDerivAt.sub_const (r q)).fderiv]
    rfl
  have H₀ : Simple e (region (d ×ˢ univ) 0) (slice (hom r (r q)) 0) {r q} := by
    refine ⟨?_,?_⟩
    · rw [hom_zero,blend_region]
      intro p
      rw [Finset.mem_singleton,sub_eq_zero]
      exact ⟨fun hu => ⟨hu.symm ▸ hm hq,hu⟩,And.right⟩
    intro p hp
    rw [Finset.mem_singleton.mp hp,h₀]
    exact one_ne_zero
  have H₁ : Simple e (region (d ×ˢ univ) 1) (slice (hom r (r q)) 1) {q} := by
    refine ⟨?_,?_⟩
    · rw [hom_one,blend_region]
      intro p
      rw [Finset.mem_singleton,sub_eq_zero]
      exact ⟨fun hu => hu.symm ▸ ⟨hq,rfl⟩,fun h => hi h.1 hq h.2⟩
    intro p hp
    rw [Finset.mem_singleton.mp hp,h₁]
    exact (jac_ne_iff e r q).mpr hr
  have he := conservation (hd.prod isOpen_univ) hf (hom_compact hk hdk hc hb (hm hq)) H₀ H₁
  rw [indexSum,indexSum,Finset.sum_singleton,Finset.sum_singleton,h₀,h₁] at he
  by_contra! hn
  rcases hn.eq_or_lt with h|h <;> norm_num [sgn,h] at he

end SphereQ.Relative
end
