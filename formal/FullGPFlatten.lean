import FullGPData

/-!
# Local coordinates for a regular level set with a time boundary

The last coordinates are the equations themselves. In the first
coordinates an active linear time constraint becomes a nonzero
linear half-space. Inactive constraints are represented by zero.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP

variable {X Z K : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ X] in
theorem transverse_inverse (A : X →L[ℝ] Z) (r : X →L[ℝ] ℝ)
    (ha : Surjective A) (hr : r = 0 ∨ Surjective (r.prod A)) :
    ∃ B : Z →L[ℝ] X, ∀ z, A (B z) = z ∧ r (B z) = 0 := by
  rcases hr with rfl|hr
  · obtain ⟨B,hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr ha)
    exact ⟨B.toContinuousLinearMap,fun z => ⟨DFunLike.congr_fun hB z,rfl⟩⟩
  obtain ⟨B,hB⟩ := (r.prod A).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hr)
  refine ⟨B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Z),fun z => ?_⟩
  have h : (r (B (0,z)),A (B (0,z))) = (0,z) := DFunLike.congr_fun hB (0,z)
  exact ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩

theorem linear_split (A : X →L[ℝ] Z) (r : X →L[ℝ] ℝ)
    (ha : Surjective A) (hr : r = 0 ∨ Surjective (r.prod A))
    (hd : finrank ℝ X = finrank ℝ K + finrank ℝ Z) :
    ∃ (L : X →L[ℝ] K) (l : K →L[ℝ] ℝ),
      Injective (L.prod A) ∧ l.comp L = r ∧ (l = 0 ↔ r = 0) := by
  obtain ⟨_,_,he⟩ := GP.kernel_coordinates A ha
  let U := A.toLinearMap.ker
  have hu : finrank ℝ U = finrank ℝ K := Nat.add_right_cancel (he.symm.trans hd)
  let E : U ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq hu
  obtain ⟨B,hB⟩ := transverse_inverse A r ha hr
  let H := ContinuousLinearMap.id ℝ X - B.comp A
  have hh (x) : H x ∈ U := by
    change A (x-B (A x)) = 0
    rw [map_sub,(hB _).1,sub_self]
  let Q := H.codRestrict U hh
  let L := E.toContinuousLinearMap.comp Q
  let l := r.comp (U.subtypeL.comp E.symm.toContinuousLinearMap)
  have hl : l.comp L = r := by
    apply ContinuousLinearMap.ext
    intro x
    change r ((E.symm (E (Q x))).val) = r x
    rw [E.symm_apply_apply]
    change r (x-B (A x)) = r x
    rw [map_sub,(hB _).2,sub_zero]
  refine ⟨L,l,?_,hl,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : Q x = 0 := E.injective ((show E (Q x) = 0 from
      congrArg Prod.fst hx).trans (map_zero E).symm)
    have h₀ : A x = 0 := congrArg Prod.snd hx
    have hz : x-B (A x) = 0 := congrArg Subtype.val he
    rwa [h₀,map_zero,sub_zero] at hz
  · constructor
    · intro hz
      rw [← hl,hz]
      rfl
    · intro hz
      unfold l
      rw [hz]
      rfl

/-- A smooth coordinate change on open sets in which the prescribed
set is exactly a coordinate plane or half-plane. -/
def FlatAt (K Z : Type)
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (s : Set X) (x : X) (interiorPoint : Prop) : Prop :=
  ∃ (e : OpenPartialHomeomorph X (K × Z)) (l : K →L[ℝ] ℝ),
    x ∈ e.source ∧ e x = 0 ∧ (l = 0 ↔ interiorPoint) ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.source, y ∈ s ↔ (e y).2 = 0 ∧ 0 ≤ l (e y).1

theorem flatten (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {s : Set X} {x : X} {g : X → Z} (hs : ContDiff ℝ ∞ g) (hz : g x = 0)
    (ha : Surjective (fderiv ℝ g x)) (r : X →L[ℝ] ℝ)
    (hr : r = 0 ∨ Surjective (r.prod (fderiv ℝ g x)))
    (hd : finrank ℝ X = finrank ℝ K + finrank ℝ Z)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ s ↔ g y = 0 ∧ 0 ≤ r (y-x))
    {P : Prop} (hp : r = 0 ↔ P) : FlatAt K Z s x P := by
  let := FiniteDimensional.complete ℝ X
  obtain ⟨L,l,hi,hl,he⟩ := linear_split _ _ ha hr hd
  let G := fun y => (L (y-x),g y)
  have hG : ContDiff ℝ ∞ G :=
    (L.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk hs
  have h₀ : G x = 0 := Prod.ext (by simp [G]) hz
  have hL : HasFDerivAt (fun y => L (y-x)) L x := by
    exact L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have hI : Injective (fderiv ℝ G x) := by
    rw [show fderiv ℝ G x = _ from (hL.prodMk
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv]
    exact hi
  have hdim : finrank ℝ X = finrank ℝ (K × Z) := by rw [finrank_prod,hd]
  obtain ⟨A,hA⟩ := derivative_equiv (hG.contDiffAt (x:=x)) hI hdim
  let e := (hG.contDiffAt (x:=x)).toOpenPartialHomeomorph G hA (by simp)
  have hx : x ∈ e.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hn : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ G y) :=
    (hG.continuous_fderiv (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hI)
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp (hm.and hn)
  let f := e.restrOpen U ho
  refine ⟨f,l,⟨hx,hx'⟩,h₀,he.trans hp,hG.contDiffOn,?_,?_⟩
  · intro z hz'
    have hu : f.symm z ∈ U := (f.map_target hz').2
    obtain ⟨B,hB⟩ := derivative_equiv hG.contDiffAt (hU hu).2 hdim
    exact (f.contDiffAt_symm hz' hB hG.contDiffAt).contDiffWithinAt
  · intro y hy
    change y ∈ s ↔ g y = 0 ∧ 0 ≤ l (L (y-x))
    rw [show l (L (y-x)) = r (y-x) from DFunLike.congr_fun hl _]
    exact (hU hy.2).1

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.flatten
