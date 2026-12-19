import EversionLowerImplicit

/-!
# Stability of the boundary charges

Isolate the compact zero set inside a compact neighbourhood W. For
small perturbations no zeros in W escape its interior, and every
boundary zero lies in one of the disjoint neighbourhoods provided by
the implicit function theorem. There is one root of unchanged sign in
each such neighbourhood.
-/

noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → Z} {g : ι → E → ℝ} {U W V : Set E}

theorem cut_subset (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) (hw : IsCompact W) (hw' : W ⊆ U)
    (hv : IsOpen V) (h : cut W f g ⊆ V) :
    ∀ᶠ d : Offset E Z in 𝓝 0, cut W (perturb f d) g ⊆ V := by
  suffices ∀ᶠ d : Offset E Z in 𝓝 0, ∀ x ∈ W,
      perturb f d x = 0 → (∀ i, 0 ≤ g i x) → x ∈ V from
    this.mono fun _ ht _ hx => ht _ hx.1 hx.2.1 hx.2.2
  apply hw.eventually_forall_of_forall_eventually
  intro x hx
  have h₀ := hu.mem_nhds (hw' hx)
  by_cases hz : f x = 0
  · by_cases hp : ∀ i, 0 ≤ g i x
    · have hvx := h ⟨hx,hz,hp⟩
      filter_upwards [(continuous_snd.tendsto ((0 : Offset E Z),x)).eventually
        (hv.eventually_mem hvx)] with w hm
      exact fun _ _ => hm
    · push Not at hp
      obtain ⟨i,hi⟩ := hp
      filter_upwards [(continuous_snd.tendsto ((0 : Offset E Z),x)).eventually
        (((hg i).contDiffAt h₀).continuousAt.tendsto.eventually (gt_mem_nhds hi))] with w hm
      exact fun _ h' => (hm.not_ge (h' i)).elim
  · have hc : ContinuousAt (fun w : Offset E Z × E => perturb f w.1 w.2) (0,x) :=
      (perturb_joint (hf.contDiffAt h₀) 0).continuousAt.comp
        (x := ((0 : Offset E Z),x)) (f := Prod.swap) continuous_swap.continuousAt
    have hn : perturb f 0 x ≠ 0 := by rwa [perturb_zero]
    filter_upwards [hc.eventually_ne hn] with w hw
    exact fun h' => (hw h').elim

theorem compact_cut (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) (hw : IsCompact W) (hw' : W ⊆ U)
    (hk : cut U f g ⊆ interior W) :
    ∀ᶠ d : Offset E Z in 𝓝 0, IsCompact (cut (interior W) (perturb f d) g) := by
  have hm : cut W f g ⊆ interior W := fun _ hx => hk ⟨hw' hx.1,hx.2⟩
  filter_upwards [cut_subset hu hf hg hw hw' isOpen_interior hm] with d hd
  have he : cut (interior W) (perturb f d) g = cut W (perturb f d) g :=
    Subset.antisymm (fun _ hx => ⟨interior_subset hx.1,hx.2⟩) (fun _ hx => ⟨hd hx,hx.2⟩)
  rw [he]
  apply hw.of_isClosed_subset _ (fun _ hx => hx.1)
  have hv : ContinuousOn (perturb f d) W := fun x hx =>
    (perturb_smooth (hf.contDiffAt (hu.mem_nhds (hw' hx))) d).continuousAt.continuousWithinAt
  have h₁ := hv.preimage_isClosed_of_isClosed hw.isClosed (isClosed_singleton (x := (0 : Z)))
  have h₂ (i) := ((hg i).continuousOn.mono hw').preimage_isClosed_of_isClosed
    hw.isClosed (isClosed_Ici (a := (0 : ℝ)))
  have hcl := h₁.inter (isClosed_iInter h₂)
  convert hcl using 1
  ext x
  simp only [cut,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_singleton_iff,
    mem_iInter,mem_Ici]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun i => ⟨h.1,h.2.2 i⟩⟩,
    fun h => ⟨h.1.1,h.1.2,fun i => (h.2 i).2⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] [Fintype ι]

theorem face_patch (e : (Z × ℝ) ≃L[ℝ] E) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hk : cut U f g ⊆ interior W)
    (hone : ∀ i j, ∀ x ∈ cut U f g, g i x = 0 → g j x = 0 → i = j)
    {i : ι} {x : E} (hx : x ∈ face U f g i)
    (hi : Injective ((fderiv ℝ f x).prod (fderiv ℝ (g i) x)))
    {A : Set E} (ha : A ∈ 𝓝 x) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ d : Offset E Z in 𝓝 0,
        (∃! y, y ∈ O ∧ y ∈ face (interior W) (perturb f d) g i) ∧
        ∀ y ∈ O, y ∈ A ∧ (∀ j, j ≠ i → 0 < g j y) ∧
          Injective ((fderiv ℝ (perturb f d) y).prod (fderiv ℝ (g i) y)) ∧
          sign (weight e (perturb f d) (g i) y) = sign (weight e f (g i) x) := by
  have hm := hu.mem_nhds hx.1.1
  have hother : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → 0 < g j y := by
    apply eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hp : 0 < g j x := lt_of_le_of_ne (hx.1.2.2 j)
      (fun hz => he (hone j i x hx.1 hz.symm hx.2))
    exact (((hg j).contDiffAt hm).continuousAt.tendsto.eventually
      (lt_mem_nhds hp)).mono fun _ h _ => h
  let G := fun z : E × Offset E Z => (perturb f z.2 z.1,g i z.1)
  have hG : ContDiffAt ℝ ∞ G (x,0) :=
    (perturb_joint (hf.contDiffAt hm) 0).prodMk
      (((hg i).contDiffAt hm).comp (x,(0 : Offset E Z)) (f := Prod.fst) contDiffAt_fst)
  have hz : G (x,0) = 0 := Prod.ext (by change perturb f 0 x = 0; rw [perturb_zero,hx.1.2.1]) hx.2
  have hinj : Injective (fderiv ℝ (fun y => G (y,0)) x) := by
    have he := ((hf.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt.prodMk
      (((hg i).contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
    simp only [G,perturb_zero]
    rw [he.fderiv]
    exact hi
  have ht : Tendsto (Prod.fst : E × Offset E Z → E) (𝓝 (x,0)) (𝓝 x) :=
    continuous_fst.tendsto _
  have hnear := (ht.eventually (eventually_mem_set.mpr
    (isOpen_interior.mem_nhds (hk hx.1)))).and ((ht.eventually (eventually_mem_set.mpr ha)).and
    ((ht.eventually hother).and (persistent_sign e hm hu hf ((hg i).contDiffAt hm) hi)))
  obtain ⟨O,hO,hxO,hp⟩ := simple_persists (equal_dim e) hG hz hinj hnear
  refine ⟨O,hO,hxO,?_⟩
  filter_upwards [hp] with d hd
  refine ⟨?_,fun y hy => (hd.1 y hy).2⟩
  obtain ⟨y,⟨hy,he⟩,he'⟩ := hd.2
  change (perturb f d y,g i y) = (0,0) at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  refine ⟨y,⟨hy,⟨(hd.1 y hy).1,h₁,?_⟩,h₂⟩,?_⟩
  · intro j
    by_cases hji : j = i
    · rw [hji,h₂]
    exact ((hd.1 y hy).2.2.1 j hji).le
  · rintro z ⟨hzO,hz⟩
    exact he' z ⟨hzO,Prod.ext hz.1.2.1 hz.2⟩


end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.face_patch
