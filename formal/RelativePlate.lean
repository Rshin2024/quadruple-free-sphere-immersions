import RelativeBridge

/-!
# A flat chart along a proper embedded disk

The chart is affine in its last coordinate. The inverse function
theorem controls nearby preimages. Compactness of the rest of the
closed disk excludes other sheets in the chart.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

structure Embedded (B : Set Pt) (d k : Set Plane) (g : Plane → Pt)
     : Prop extends Sheet B d k g where
  connected : IsPreconnected d
  inj : InjOn g d
  rank : ∀ p ∈ d, Injective (fderiv ℝ g p)

def lift (g : Plane → Pt) (v : Pt) (z : TestPoint) := offset g z.1 v z.2
def box (p : Plane) (r : ℝ) := ball p r ×ˢ Ioo (-r) r

structure Plate (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (p : Plane)
    (v : Pt) (r : ℝ) : Prop where
  pos : 0 < r
  sub : ball p r ⊆ d
  around : lift g v '' box p r ∈ 𝓝 (g p)
  inside : MapsTo (lift g v) (box p r) B
  unique : ∀ z ∈ box p r, ∀ q ∈ d, g q = lift g v z → q = z.1 ∧ z.2 = 0

variable {B : Set Pt} {d k : Set Plane} {g : Plane → Pt}
  {p : Plane} {x a v : Pt} {r t : ℝ}

theorem lift_zero (g : Plane → Pt) (v : Pt) (p : Plane) : lift g v (p,0) = g p :=
  by simp [lift,offset]

theorem lift_jac (hd : DifferentiableAt ℝ g p) (v : Pt) :
    jac eTest (lift g v) (p,0) = pairing (normal4 g p) v := by
  have he : lift g v = test g (fun s => s • (-v)) := by
    funext z
    simp [lift,offset,test,sub_eq_add_neg]
  have hv : HasDerivAt (fun s : ℝ => s • (-v)) (-v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (-v)
  rw [he,test_jac hd hv,pairing_neg,neg_neg]

theorem Sheet.plate (h : Sheet B d k g) (hb : Room B) (hp : p ∈ d)
    (hi : ∀ q ∈ d, g q = g p → q = p) (hv : pairing (normal4 g p) v ≠ 0) :
    ∃ r, Plate B d g p v r := by
  have hd := h.smooth.contDiffAt (h.opened.mem_nhds hp)
  have hl : ContDiffAt ℝ ∞ (lift g v) (p,0) :=
    (hd.comp (p,(0:ℝ)) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hn := (jac_ne_iff eTest (lift g v) (p,0)).mp
    ((lift_jac (hd.differentiableAt (by simp)) v).trans_ne hv)
  obtain ⟨A,hA⟩ := ChartMovie.Crossing.derivative_equiv hl hn eTest.symm.toLinearEquiv.finrank_eq
  let T := hl.toOpenPartialHomeomorph (lift g v) hA (by simp)
  have hm : (p,(0:ℝ)) ∈ T.source := hl.mem_toOpenPartialHomeomorph_source hA (by simp)
  let U := (fun q : Plane => (q,(0:ℝ))) ⁻¹' T.source
  have hu : IsOpen U := T.open_source.preimage (continuous_id.prodMk continuous_const)
  have ho := ((h.compact.diff hu).image_of_continuousOn
    (h.on_closed.mono (show k \ U ⊆ k from sdiff_subset))).isClosed.isOpen_compl
  have hclear : g p ∈ (g '' (k \ U))ᶜ := by
    rintro ⟨q,⟨hq,hq'⟩,he⟩
    have hq₀ := h.proper q hq (he.symm ▸ h.inside hp)
    exact hq' ((hi q hq₀ he).symm ▸ (show p ∈ U from hm))
  have hz : lift g v (p,0) ∈ B ∩ (g '' (k \ U))ᶜ := by
    rw [lift_zero]; exact ⟨h.inside hp,hclear⟩
  have hs : T.source ∩ lift g v ⁻¹' (B ∩ (g '' (k \ U))ᶜ) ∈ 𝓝 (p,(0:ℝ)) :=
    inter_mem (T.open_source.mem_nhds hm)
      (hl.continuousAt.preimage_mem_nhds ((hb.opened.inter ho).mem_nhds hz))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs
    (continuousAt_fst.preimage_mem_nhds (h.opened.mem_nhds hp)))
  have he : box p r = ball (p,(0:ℝ)) r := by
    ext z
    simp [box,mem_ball,Prod.dist_eq,abs_lt]
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · intro q hq
    exact (hr' (show (q,(0:ℝ)) ∈ ball (p,(0:ℝ)) r by
      rw [← he]; exact ⟨hq,neg_lt_zero.mpr hr,hr⟩)).2
  · rw [← lift_zero g v p]
    exact T.image_mem_nhds hm (he.symm ▸ ball_mem_nhds _ hr)
  · intro z hz
    exact (hr' (he ▸ hz)).1.2.1
  intro z hz q hq heq
  have hx := (hr' (he ▸ hz)).1
  have hq' : q ∈ U := by
    by_contra ho'
    exact hx.2.2 ⟨q,⟨h.sub hq,ho'⟩,heq⟩
  have ht : (q,(0:ℝ)) = z := T.injOn hq' hx.1 ((lift_zero g v q).trans heq)
  exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht.symm⟩

theorem Plate.bridge (h : Plate B d g p v r) (hv : pairing (normal4 g p) v ≠ 0)
    (ht : t ∈ Ioo 0 r) : Bridge B d g p v t := by
  have hp := mem_ball_self (x := p) h.pos
  have hm (s : ℝ) (hs : s ∈ Icc (-t) t) : (p,s) ∈ box p r :=
    ⟨hp,(neg_lt_neg ht.2).trans_le hs.1,hs.2.trans_lt ht.2⟩
  exact ⟨h.sub hp,hv,ht.1,fun s hs => h.inside (hm s hs),
    fun q hq s hs => h.unique _ (hm s hs) q hq⟩

theorem pairing_self (v : Pt) (hv : v ≠ 0) : 0 < pairing v v := by
  have he : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  unfold pairing
  rcases he with h|h|h <;> nlinarith [sq_pos_of_ne_zero h]

private theorem parallel {a b : Pt} (ha : a ≠ 0) (he : MarkedLabels.cross a b = 0) :
    ∃ t : ℝ, b = t • a := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun z : Pt => z.2.1) he
  have h₃ := congrArg (fun z : Pt => z.2.2) he
  simp [MarkedLabels.cross] at h₁ h₂ h₃
  have hx : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
    by_contra! h
    exact ha (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  rcases hx with h|h|h
  · refine ⟨b.1/a.1,?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> nlinarith
  · refine ⟨b.2.1/a.2.1,?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> nlinarith
  · refine ⟨b.2.2/a.2.2,?_⟩
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> nlinarith

theorem Embedded.normal_ne (h : Embedded B d k g) (hp : p ∈ d) : normal4 g p ≠ 0 := by
  have hi := h.rank p hp
  have h₀ : fderiv ℝ g p (basis 0) ≠ 0 := by
    intro hz
    have he := hi (hz.trans (map_zero _).symm)
    have hc := congrArg (fun y : Plane => y 0) he
    norm_num [basis] at hc
  intro hz
  obtain ⟨t,ht⟩ := parallel h₀ hz
  rw [← map_smul] at ht
  have hc := congrArg (fun y : Plane => y 1) (hi ht)
  norm_num [basis] at hc

theorem Embedded.plate (h : Embedded B d k g) (hb : Room B) (hp : p ∈ d) :
    ∃ r, Plate B d g p (normal4 g p) r :=
  h.toSheet.plate hb hp (fun _ hq => h.inj hq hp) (pairing_self _ (h.normal_ne hp)).ne'

end SphereQ.Relative
end
