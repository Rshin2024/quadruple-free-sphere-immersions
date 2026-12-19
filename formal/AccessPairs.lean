import AccessSard

/-!
# Generic self-transversality at double points

We include a possible nonzero common conormal among the unknowns.
The two plane derivatives paired with that conormal give four scalar
equations besides equality of the two values. The resulting square
system has full parameter control by first-jet interpolation. A zero
with nonzero conormal would be singular by rescaling the conormal.
This reduces double-point transversality to the square Sard theorem.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

abbrev DoubleData := P × P × Form
abbrev DoubleValues := Y × PlaneForm × PlaneForm

theorem double_dim : Module.finrank ℝ DoubleData = Module.finrank ℝ DoubleValues := by
  simp [DoubleData,DoubleValues,Form,PlaneForm,dual_dim,Module.finrank_prod,P,Y]

def doubleTest (f : Map) (c d : S) (z : DoubleData) : DoubleValues :=
  (f (param c z.1) - f (param d z.2.1),
    z.2.2.comp (derivAt f c z.1),z.2.2.comp (derivAt f d z.2.1))

def doubleFamily (f : Map) (c d : S) (z : DoubleData × Coeff) :=
  doubleTest (adjust f z.2) c d z.1

variable {f : Map} {c d : S} {z : DoubleData}

theorem double_smooth (hf : Imm f) (c d : S) :
    ContDiff ℝ ∞ (doubleFamily f c d) := by
  have h₁ : ContDiff ℝ ∞ (fun z : DoubleData × Coeff => (z.2,z.1.1)) :=
    contDiff_snd.prodMk contDiff_fst.fst
  have h₂ : ContDiff ℝ ∞ (fun z : DoubleData × Coeff => (z.2,z.1.2.1)) :=
    contDiff_snd.prodMk contDiff_fst.snd.fst
  exact (((adjust_joint hf c).comp h₁).sub ((adjust_joint hf d).comp h₂)).prodMk
    ((contDiff_fst.snd.snd.clm_comp ((adjust_jet_joint hf c).comp h₁)).prodMk
      (contDiff_fst.snd.snd.clm_comp ((adjust_jet_joint hf d).comp h₂)))

theorem form_right {n : Form} (hn : n ≠ 0) : ∃ v : Y, n v = 1 := by
  have hh : ∃ x, n x ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨x,hx⟩ := hh
  exact ⟨(n x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]⟩

theorem double_onto (hf : Imm f) (B : Coeff)
    (h : param c z.1 ≠ param d z.2.1) (hn : z.2.2 ≠ 0) :
    Surjective (fderiv ℝ (doubleFamily f c d) (z,B)) := by
  obtain ⟨v,hv⟩ := form_right hn
  apply affine_onto (double_smooth hf c d)
  rintro ⟨y,l,m⟩
  obtain ⟨D,hx,hy,h₁,h₂⟩ := two_jets h y 0 (l.smulRight v) (m.smulRight v)
  have ht (u : PlaneForm) : z.2.2.comp (u.smulRight v) = u := by
    apply ContinuousLinearMap.ext
    intro p
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,
      hv,smul_eq_mul,mul_one]
  refine ⟨D,fun r => ?_⟩
  simp only [doubleFamily,doubleTest,adjust_value,adjust_jet hf,hx,hy,h₁,h₂,
    ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul,ht,smul_zero,add_zero,
    Prod.smul_mk,Prod.mk_add_mk]
  exact Prod.ext (by abel) rfl

theorem double_singular (hf : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ f) (c d : S) (z : DoubleData)
    (hz : doubleTest f c d z = 0)
    (hi : Injective (fderiv ℝ (doubleTest f c d) z)) : z.2.2 = 0 := by
  let v : DoubleData := (0,0,z.2.2)
  let g := doubleTest f c d
  have ht (t : ℝ) : g (z + t • v) = 0 := by
    have h₀ : f (param c z.1) - f (param d z.2.1) = 0 := congrArg Prod.fst hz
    have h₁ : z.2.2.comp (derivAt f c z.1) = 0 := congrArg (fun w : DoubleValues => w.2.1) hz
    have h₂ : z.2.2.comp (derivAt f d z.2.1) = 0 := congrArg (fun w : DoubleValues => w.2.2) hz
    simp [g,doubleTest,v,h₀,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,h₁,h₂]
  have hs : ContDiff ℝ ∞ g := by
    have hu (x : S) : ContDiff ℝ ∞ (f ∘ param x) := (hf.comp (param_smooth x)).contDiff
    have hu' (x : S) : ContDiff ℝ ∞ (derivAt f x) := (hu x).fderiv_right le_rfl
    exact (((hu c).comp contDiff_fst).sub ((hu d).comp contDiff_snd.fst)).prodMk
      ((contDiff_snd.snd.clm_comp ((hu' c).comp contDiff_fst)).prodMk
        (contDiff_snd.snd.clm_comp ((hu' d).comp contDiff_snd.fst)))
  have hv : HasDerivAt (fun t : ℝ => z + t • v) v 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z).congr_deriv (one_smul _ _)
  have hd := (hs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hv' : fderiv ℝ g z v = 0 :=
    hd.unique ((hasDerivAt_const (0 : ℝ) (0 : DoubleValues)).congr_of_eventuallyEq
      (Eventually.of_forall ht))
  have hzero : v = 0 := hi (hv'.trans (map_zero _).symm)
  exact congrArg (fun w : DoubleData => w.2.2) hzero

def Spans (L M : P →L[ℝ] Y) : Prop := ∀ v : Y, ∃ a b, L a - M b = v

theorem spans_of_noncritical (c d : S) (p q : P) (he : f (param c p) = f (param d q))
    (h : ∀ n : Form, n ≠ 0 → doubleTest f c d (p,q,n) ≠ 0) :
    Spans (derivAt f c p) (derivAt f d q) := by
  let A := derivAt f c p
  let B := derivAt f d q
  let L := (A.comp (ContinuousLinearMap.fst ℝ P P)) -
    (B.comp (ContinuousLinearMap.snd ℝ P P))
  intro v
  by_contra hn
  have hv : v ∉ L.toLinearMap.range := by
    rintro ⟨⟨a,b⟩,hv⟩
    exact hn ⟨a,b,hv⟩
  obtain ⟨n,hn',hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let N := n.toContinuousLinearMap
  have h0 (a b : P) : N (A a - B b) = 0 :=
    (LinearMap.le_ker_iff_map.mpr hz) (show L (a,b) ∈ L.toLinearMap.range from ⟨(a,b),rfl⟩)
  have hA : N.comp A = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    simpa using h0 a 0
  have hB : N.comp B = 0 := by
    apply ContinuousLinearMap.ext
    intro b
    simpa using h0 0 b
  exact h N (fun hN => hn' (by change N v = 0; rw [hN]; rfl))
    (Prod.ext (sub_eq_zero.mpr he) (Prod.ext hA hB))

/-- At a double point the two actual tangent planes span the ambient
three-space, in the finite atlas used for incidence maps. -/
def Pairs (f : Map) : Prop :=
  ∀ i j : Bool, ∀ p q : P, param (origin i) p ≠ param (origin j) q →
    f (param (origin i) p) = f (param (origin j) q) →
    Spans (derivAt f (origin i) p) (derivAt f (origin j) q)

theorem pairs_ae (hf : Imm f) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), Pairs (adjust f B) := by
  unfold Pairs
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  let c := origin i
  let d := origin j
  filter_upwards [regular_values (double_smooth hf c d) double_dim] with B hB
  intro p q hp he
  apply spans_of_noncritical c d p q he
  intro n hn hz
  have hi := hB (p,q,n) hz (double_onto hf B (z := (p,q,n)) hp hn)
  have himm : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ (adjust f B) := adjust_smooth hf B
  exact hn (double_singular himm c d (p,q,n) hz hi)

end SphereQ.Access
end
#print axioms SphereQ.Access.pairs_ae
