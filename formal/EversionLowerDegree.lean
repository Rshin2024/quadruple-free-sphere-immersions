import EversionLowerPersistence

/-!
# Oriented boundary conservation with arbitrary interior zeros

Only the boundary roots need be simple. A small affine perturbation
regularizes the interior after restricting to a fixed relatively compact
neighbourhood, and preserves the signed count on every face.
-/

noncomputable section
open Set Function Filter Module
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype ι]
  {U W : Set E} {f : E → Z} {g : ι → E → ℝ}

theorem stable_face (e : (Z × ℝ) ≃L[ℝ] E) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hc : IsCompact (cut U f g))
    (hone : ∀ i j, ∀ x ∈ cut U f g, g i x = 0 → g j x = 0 → i = j)
    (hw : IsCompact W) (hw' : W ⊆ U) (hk : cut U f g ⊆ interior W)
    (i : ι) (hb : ∀ x ∈ cut U f g, g i x = 0 →
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x))) :
    ∀ᶠ d : Offset E Z in 𝓝 0,
      (∀ y ∈ face (interior W) (perturb f d) g i,
        (∀ j, j ≠ i → 0 < g j y) ∧
        Injective ((fderiv ℝ (perturb f d) y).prod (fderiv ℝ (g i) y))) ∧
      charge e U f g i = charge e (interior W) (perturb f d) g i := by
  classical
  let B := face U f g i
  have hB : B.Finite := face_finite e hu hf hg hc i hb
  obtain ⟨A,ha,hdis⟩ := hB.t2_separation
  choose O ho hm hlocal using fun x : B =>
    face_patch e hu hf hg hk hone x.property (hb _ x.property.1 x.property.2)
      ((ha x.val).2.mem_nhds (ha x.val).1)
  have : Finite B := hB.to_subtype
  let V := ⋃ x : B, O x
  have hV : IsOpen V := isOpen_iUnion ho
  let W' := W ∩ g i ⁻¹' {(0 : ℝ)}
  have hh : IsCompact W' := hw.of_isClosed_subset
    (((hg i).continuousOn.mono hw').preimage_isClosed_of_isClosed
      hw.isClosed isClosed_singleton) inter_subset_left
  have hsub : W' ⊆ U := inter_subset_left.trans hw'
  have hcover : cut W' f g ⊆ V := by
    intro x hx
    have hx' : x ∈ B := ⟨⟨hsub hx.1,hx.2⟩,hx.1.2⟩
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,hm _⟩
  filter_upwards [eventually_all.mpr hlocal,cut_subset hu hf hg hh hsub hV hcover,
    compact_cut hu hf hg hw hw' hk] with d hd hVd hK
  let B' := face (interior W) (perturb f d) g i
  have hmem (y) (hy : y ∈ B') : ∃ x : B, y ∈ O x :=
    mem_iUnion.mp (hVd ⟨⟨interior_subset hy.1.1,hy.2⟩,hy.1.2⟩)
  have hgood (y) (hy : y ∈ B') :
      (∀ j, j ≠ i → 0 < g j y) ∧
      Injective ((fderiv ℝ (perturb f d) y).prod (fderiv ℝ (g i) y)) := by
    obtain ⟨x,hx⟩ := hmem _ hy
    have h := (hd x).2 y hx
    exact ⟨h.2.1,h.2.2.1⟩
  refine ⟨hgood,?_⟩
  have hsi : interior W ⊆ U := interior_subset.trans hw'
  have hfd : ContDiffOn ℝ ∞ (perturb f d) (interior W) :=
    fun _ hy => (perturb_smooth (hf.contDiffAt (hu.mem_nhds (hsi hy))) d).contDiffWithinAt
  have hfin : HasFiniteSupport (contribution e (interior W) (perturb f d) g i) := by
    unfold HasFiniteSupport
    rw [contribution_support]
    exact face_finite e isOpen_interior hfd (fun j => (hg j).mono hsi) hK i
      fun y hy hz => (hgood y ⟨hy,hz⟩).2
  choose q hq huniq using fun x : B => (hd x).1
  let Q := fun x : E => if hx : x ∈ B then q ⟨x,hx⟩ else x
  have hQ (x : B) : Q x.val = q x := by simp [Q,x.property]
  rw [charge_eq,charge_eq]
  suffices h : InjOn Q (support (contribution e U f g i)) ∧
      support (contribution e (interior W) (perturb f d) g i) ⊆
        Q '' support (contribution e U f g i) ∧
      ∀ x ∈ support (contribution e U f g i),
        contribution e U f g i x = contribution e (interior W) (perturb f d) g i (Q x) from
    (transport_sum hfin h.1 h.2.1 h.2.2).2
  rw [contribution_support,contribution_support]
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy he
    by_contra hn
    let x' : B := ⟨x,hx⟩
    let y' : B := ⟨y,hy⟩
    have hh' : q x' = q y' := (hQ x').symm.trans (he.trans (hQ y'))
    have h₁ := ((hd x').2 _ (hq x').1).1
    have h₂ := ((hd y').2 _ (hq y').1).1
    rw [hh'] at h₁
    exact disjoint_left.mp (hdis hx hy hn) h₁ h₂
  · intro y hy
    obtain ⟨x,hx⟩ := hmem y hy
    exact ⟨x.val,x.property,(hQ x).trans (huniq x y ⟨hx,hy⟩).symm⟩
  · intro x hx
    let x' : B := ⟨x,hx⟩
    rw [contribution,if_pos hx,contribution,show Q x = q x' from hQ x',if_pos (hq x').2]
    exact ((hd x').2 _ (hq x').1).2.2.2.symm


theorem signed_boundary (e : (Z × ℝ) ≃L[ℝ] E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hc : IsCompact (cut U f g))
    (hone : ∀ i j, ∀ x ∈ cut U f g, g i x = 0 → g j x = 0 → i = j)
    (hb : ∀ i, ∀ x ∈ cut U f g, g i x = 0 →
      Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x))) :
    ∑ i, charge e U f g i = 0 := by
  obtain ⟨W,hw,hk,hw'⟩ := exists_compact_between hc ho (fun _ h => h.1)
  obtain ⟨d,hreg,hcompact,hstab⟩ := regular_affine ho hf
    ((compact_cut ho hf hg hw hw' hk).and (eventually_all.mpr
      fun i => stable_face e ho hf hg hc hone hw hw' hk i (hb i)))
  have hvu : interior W ⊆ U := interior_subset.trans hw'
  have hfd : ContDiffOn ℝ ∞ (perturb f d) (interior W) :=
    fun _ hy => (perturb_smooth (hf.contDiffAt (ho.mem_nhds (hvu hy))) d).contDiffWithinAt
  refine (Finset.sum_congr rfl (fun i _ => (hstab i).2)).trans ?_
  apply regular_boundary e isOpen_interior hfd (fun i => (hg i).mono hvu) hcompact
  · intro i j x hx hi hj
    by_contra hn
    exact ((hstab i).1 x ⟨hx,hi⟩).1 j (Ne.symm hn) |>.ne hj.symm
  · exact fun i x hx hi => ((hstab i).1 x ⟨hx,hi⟩).2
  · exact fun x hx => hreg x (hvu hx.1) hx.2.1

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.signed_boundary

