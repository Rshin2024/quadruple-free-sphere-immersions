import SphereEvents
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-!
# Parametric regular values in nonpositive expected dimension

For a smooth map F : X × D → Z, restrict to those zeros where the full
derivative is surjective. If dim X ≤ dim Z, almost every parameter in D
makes the partial derivative in X surjective at every such zero.
We use local inverse coordinates on the zero set and the singular
Jacobian theorem in dimension dim D. Surjective linear padding covers
the case of strictly lower dimension as well.
-/

noncomputable section
open Set Filter Function MeasureTheory ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.GP

section Rank
variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ K]

theorem linear_onto (hd : Module.finrank ℝ K ≤ Module.finrank ℝ E) :
    ∃ L : E →L[ℝ] K, Surjective L := by
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨L,hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  exact ⟨L.toContinuousLinearMap,fun x => ⟨j x,DFunLike.congr_fun hL x⟩⟩

omit [FiniteDimensional ℝ K] in
theorem kernel_coordinates (A : E →L[ℝ] K) (ha : Surjective A) :
    ∃ Q : E →L[ℝ] A.ker, Injective (Q.prod A) ∧
      Module.finrank ℝ E = Module.finrank ℝ A.ker + Module.finrank ℝ K := by
  obtain ⟨q,hq⟩ := A.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.ker.injective_subtype)
  let Q := q.toContinuousLinearMap
  refine ⟨Q,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have ha' : A x = 0 := congrArg Prod.snd hx
    let v : A.ker := ⟨x,ha'⟩
    have hv : Q x = v := DFunLike.congr_fun hq v
    have hz : v = 0 := hv.symm.trans (congrArg Prod.fst hx)
    exact congrArg Subtype.val hz
  · have hd := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ha,finrank_top,add_comm] at hd
    exact hd.symm

end Rank

variable {X D Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def partialD (F : X × D → Z) (z : X × D) : X →L[ℝ] Z :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X D)

def singularZeros (F : X × D → Z) : Set (X × D) :=
  {z | F z = 0 ∧ Surjective (fderiv ℝ F z) ∧ ¬Surjective (partialD F z)}

def exceptional (F : X × D → Z) : Set D := Prod.snd '' singularZeros F

variable {F : X × D → Z}

theorem partialD_eq (hs : ContDiff ℝ ∞ F) (x : X) (d : D) :
    partialD F (x,d) = fderiv ℝ (fun u => F (u,d)) x := by
  have h : HasFDerivAt (fun u : X => (u,d)) (ContinuousLinearMap.inl ℝ X D) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const d x)
  exact ((hs.differentiable (by simp) (x,d)).hasFDerivAt.comp x h).fderiv.symm

variable [FiniteDimensional ℝ D]

/-- If the parameter projection of a local parametrization of the zeros
is regular, its tangent vectors can cancel any given parameter velocity. -/
theorem projection_singular (hs : ContDiff ℝ ∞ F) {R : D → X × D} {p : D}
    (hr : DifferentiableAt ℝ R p) (hz : ∀ᶠ q in 𝓝 p, F (R q) = 0)
    (hb : R p ∈ singularZeros F) : (fderiv ℝ (Prod.snd ∘ R) p).det = 0 := by
  let T := fderiv ℝ (Prod.snd ∘ R) p
  let A := fderiv ℝ F (R p)
  let B := fderiv ℝ R p
  have ht (v : D) : T v = (B v).2 := DFunLike.congr_fun hr.hasFDerivAt.snd.fderiv v
  have hzero : F ∘ R =ᶠ[𝓝 p] (fun _ => (0 : Z)) := hz
  have hk (v : D) : A (B v) = 0 := by
    have hh := hzero.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hs.differentiable (by simp) _) hr] at hh
    exact DFunLike.congr_fun (hh.trans (hasFDerivAt_const (0 : Z) p).fderiv) v
  by_contra hn
  have hu := T.toLinearMap.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn)
  have hi : Injective T :=
    LinearMap.ker_eq_bot.mp (T.toLinearMap.isUnit_iff_ker_eq_bot.mp hu)
  have hsur : Surjective T :=
    (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hi
  apply hb.2.2
  intro y
  obtain ⟨w,hw⟩ := hb.2.1 y
  obtain ⟨v,hv⟩ := hsur w.2
  refine ⟨w.1 - (B v).1,?_⟩
  have he : (w.1 - (B v).1, (0 : D)) = w - B v := by
    refine Prod.ext rfl ?_
    change 0 = w.2 - (B v).2
    rw [← ht,hv,sub_self]
  change A (w.1 - (B v).1,(0 : D)) = y
  rw [he,map_sub,hk,sub_zero]
  exact hw

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]

/-- A full-rank zero has local inverse coordinates. Only the germ along
the zero level is used, so no global constant-rank hypothesis is needed. -/
theorem zero_patch (hs : ContDiff ℝ ∞ F) (hd : Module.finrank ℝ X ≤ Module.finrank ℝ Z)
    {z : X × D} (hz : F z = 0) (ha : Surjective (fderiv ℝ F z)) :
    ∃ R : D → X × D, ∀ᶠ w in 𝓝 z, F w = 0 → ∃ p, R p = w ∧
      DifferentiableAt ℝ R p ∧ ∀ᶠ q in 𝓝 p, F (R q) = 0 := by
  let A := fderiv ℝ F z
  let K := A.ker
  obtain ⟨Q,hi,he⟩ := kernel_coordinates A ha
  have hk : Module.finrank ℝ K ≤ Module.finrank ℝ D := by
    rw [Module.finrank_prod] at he
    unfold K
    omega
  obtain ⟨π,hπ⟩ := linear_onto hk
  let g := fun u : X × D => (Q u,F (z+u))
  have hg₀ : g 0 = 0 := by simp [g,hz]
  have hg : ContDiff ℝ ∞ g :=
    Q.contDiff.prodMk (hs.comp (contDiff_const.add contDiff_id))
  have hdf : HasFDerivAt F A (z+0) := by
    rw [add_zero]
    exact (hs.differentiable (by simp) z).hasFDerivAt
  have hD : HasFDerivAt g (Q.prod A) 0 :=
    Q.hasFDerivAt.prodMk (hdf.comp _ ((hasFDerivAt_id _).const_add z))
  have hdim : Module.finrank ℝ (X × D) = Module.finrank ℝ (K × Z) := by
    rw [Module.finrank_prod (M := K)]
    exact he
  obtain ⟨B,hB⟩ := smooth_inverse hg₀ (Eventually.of_forall fun _ => hg.contDiffAt)
    (by rw [hD.fderiv]; exact hi) hdim
  let j : D →L[ℝ] K × Z := π.prod 0
  let R := fun p => z + B (j p)
  refine ⟨R,?_⟩
  have ht : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
    simpa only [Pi.sub_def,sub_self,id_eq] using
      (continuous_id.sub (continuous_const (y := z))).tendsto z
  have ht' : Tendsto (fun w => (Q (w-z),(0 : Z))) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun w => (Q (w-z),(0 : Z))) :=
      (Q.continuous.comp (continuous_id.sub continuous_const)).prodMk continuous_const
    simpa only [sub_self,map_zero,Prod.mk_zero_zero] using h.tendsto z
  filter_upwards [ht.eventually hB.left,ht'.eventually hB.inv_smooth,
    ht'.eventually (eventually_eventually_nhds.mpr hB.right)] with w hw hs' hr
  intro hw₀
  obtain ⟨p,hp⟩ := hπ (Q (w-z))
  have hj : j p = (Q (w-z),(0 : Z)) := Prod.ext hp rfl
  have hj' : j p = g (w-z) := by simp [hj,g,hw₀]
  refine ⟨p,?_,?_,?_⟩
  · unfold R
    rw [hj',hw,add_sub_cancel]
  · have hu : ContDiffAt ℝ ∞ B (j p) := hj.symm ▸ hs'
    exact ((hu.comp p j.contDiff.contDiffAt).differentiableAt (by simp)).const_add _
  · have htj : Tendsto j (𝓝 p) (𝓝 (Q (w-z),(0 : Z))) := by
      rw [← hj]
      exact j.continuous.tendsto _
    filter_upwards [htj.eventually hr] with q hq
    exact congrArg Prod.snd hq

variable [MeasurableSpace D] [BorelSpace D]

theorem exceptional_null (hs : ContDiff ℝ ∞ F)
    (hd : Module.finrank ℝ X ≤ Module.finrank ℝ Z) :
    (Measure.addHaar : Measure D) (exceptional F) = 0 := by
  let μ := (Measure.addHaar : Measure D)
  let B := singularZeros F
  have hpatch (z : X × D) (hz : z ∈ B) :
      ∃ U ∈ 𝓝 z, μ (Prod.snd '' (B ∩ U)) = 0 := by
    obtain ⟨R,hR⟩ := zero_patch hs hd hz.1 hz.2.1
    let g := Prod.snd ∘ R
    let C := {p | DifferentiableAt ℝ g p ∧ (fderiv ℝ g p).det = 0}
    have hc : μ (g '' C) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fderiv ℝ g) (fun _ h => h.1.hasFDerivAt.hasFDerivWithinAt) (fun _ h => h.2)
    refine ⟨_,hR,measure_mono_null ?_ hc⟩
    rintro _ ⟨w,⟨hw,hp⟩,rfl⟩
    obtain ⟨p,hpe,hpd,hpz⟩ := hp hw.1
    refine ⟨p,⟨hpd.snd,projection_singular hs hpd hpz ?_⟩,congrArg Prod.snd hpe⟩
    rwa [hpe]
  choose U hu hμ using hpatch
  obtain ⟨s,hs',hc⟩ := (HereditarilyLindelofSpace.isLindelof B).elim_nhds_subcover' U hu
  have : Countable s := hs'.to_subtype
  let W (i : s) := Prod.snd '' (B ∩ U i.val.val i.val.property)
  have hm : μ (⋃ i : s, W i) = 0 := measure_iUnion_null fun i => hμ _ _
  apply measure_mono_null _ hm
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hc hz)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,z,⟨hz,hzi⟩,rfl⟩

end SphereQ.GP
end
#print axioms SphereQ.GP.exceptional_null
