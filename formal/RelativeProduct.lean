import RelativeCoordinates

/-!
# Computing an intersection count over the ordered triples

All spatial equations carry arbitrary finite-dimensional coordinates.
The outer system cuts out the triples and the inner system counts
intersections along a path chosen separately at each triple.
-/

noncomputable section
open Set Filter Function Module MarkedLabels
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {E Z P Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
  {e : Z ≃L[ℝ] E} {d : Q ≃L[ℝ] P} {U : Set E} {V : Set P}
  {f : E → Z} {g : E × P → Q} {s : Finset E}

theorem layered_sum (hs : Simple e U f s) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ U, ∀ y ∈ V, DifferentiableAt ℝ g (x,y)) {w : E → ℝ}
    (hw : ∀ x ∈ s, ∃ a, Simple d V (fun y => g (x,y)) a ∧
      indexSum d (fun y => g (x,y)) a = w x) :
    ∃ b, Simple (e.prodCongr d) (U ×ˢ V) (fun z => (f z.1,g z)) b ∧
      indexSum (e.prodCongr d) (fun z => (f z.1,g z)) b =
        ∑ x ∈ s, sgn (jac e f x) * w x := by
  classical
  choose! a ha hi using hw
  let T := fun x => (a x).image (Prod.mk x)
  let B := s.biUnion T
  have hm (x : E) (y : P) : (x,y) ∈ B ↔ x ∈ s ∧ y ∈ a x := by
    simp [B,T]
  have hj (x) (hx : x ∈ s) (y) (hy : y ∈ a x) :
      jac (e.prodCongr d) (fun z => (f z.1,g z)) (x,y) =
        jac e f x * jac d (fun q => g (x,q)) y :=
    split_jac e d (hf x ((hs.roots x).mp hx).1)
      (hg x ((hs.roots x).mp hx).1 y (((ha x hx).roots y).mp hy).1)
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,y⟩
    rw [hm]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨h1,h2⟩ := (hs.roots x).mp hx
      obtain ⟨h3,h4⟩ := ((ha x hx).roots y).mp hy
      exact ⟨⟨h1,h3⟩,Prod.ext h2 h4⟩
    · rintro ⟨⟨h1,h2⟩,he⟩
      have hx := (hs.roots x).mpr ⟨h1,congrArg Prod.fst he⟩
      exact ⟨hx,((ha x hx).roots y).mpr ⟨h2,congrArg Prod.snd he⟩⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (hm x y).mp h
    rw [hj x hx y hy]
    exact mul_ne_zero (hs.regular x hx) ((ha x hx).regular y hy)
  have hd : (↑s : Set E).PairwiseDisjoint T := by
    intro x _ y _ hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,_,h⟩ := Finset.mem_image.mp hq
    exact hn (congrArg Prod.fst h.symm)
  unfold indexSum B
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro x hx
  unfold T
  rw [Finset.sum_image (show InjOn (Prod.mk x) (↑(a x) : Set P) from
    fun _ _ _ _ he => congrArg Prod.snd he),← hi x hx,indexSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [hj x hx y hy,MarkedAdditional.product_sgn]

variable [FiniteDimensional ℝ Z]

theorem simple_finite (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hc : IsCompact {x | x ∈ U ∧ f x = 0})
    (hr : ∀ x ∈ U, f x = 0 → jac e f x ≠ 0) :
    ∃ s, Simple e U f s := by
  classical
  have ht : {x | x ∈ U ∧ f x = 0}.Finite := by
    apply hc.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    have h := hf.contDiffAt (hu.mem_nhds hx.1)
    have hi := (jac_ne_iff e f x).mp (hr x hx.1 hx.2)
    obtain ⟨A,hA⟩ := ChartMovie.Crossing.derivative_equiv h hi e.symm.toLinearEquiv.finrank_eq
    let H := h.toOpenPartialHomeomorph f hA (by simp)
    have hm : x ∈ H.source := h.mem_toOpenPartialHomeomorph_source hA (by simp)
    refine ⟨H.source,H.open_source,Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨hy,hz⟩
      exact H.injOn hy hm (hz.2.trans hx.2.symm)
    · rintro rfl
      exact ⟨hm,hx⟩
  exact ⟨ht.toFinset,fun x => ht.mem_toFinset,
    fun x hx => hr x (ht.mem_toFinset.mp hx).1 (ht.mem_toFinset.mp hx).2⟩

end SphereQ.Relative
end
