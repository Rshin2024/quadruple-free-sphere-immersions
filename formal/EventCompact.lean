import EventIsolation

/-!
# Isolation in time from an immersion on the entire compact source

Local injectivity at a repeated source point excludes convergence of
quadruples to a partial diagonal. A tube argument then keeps all nearby
quadruples in any prescribed open neighbourhood of the original ones.
For a transverse event the defining functions exclude all additional
quadruples in this neighbourhood.
-/

noncomputable section
open Set Filter MarkedDisks ChartMovie.Pasting
open scoped ContDiff Topology
namespace ChartMovie.Crossing

theorem local_trace_injective {m : Patch → Pt} {u : Plane}
    (hs : ContDiffAt ℝ ∞ m (0,u))
    (hi : Function.Injective (fderiv ℝ (fun x => m (0,x)) u)) :
    ∃ T ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 u, ∀ t ∈ T, InjOn (fun p => m (t,p)) V := by
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ),u))).prodMk hd
  let j := ContinuousLinearMap.inr ℝ ℝ Plane
  have hj := hd.comp u (f := ⇑j) j.hasFDerivAt
  have hin : Function.Injective (fderiv ℝ (traceMap m) (0,u)) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,p⟩ hp
    unfold traceMap at hp
    rw [he.fderiv] at hp
    change (t, fderiv ℝ m (0,u) (t,p)) = (0,0) at hp
    obtain ⟨rfl,hp⟩ := Prod.mk.inj hp
    have hz : p = 0 := by
      apply (injective_iff_map_eq_zero _).mp hi
      change fderiv ℝ (m ∘ ⇑j) u p = 0
      rw [hj.fderiv]
      exact hp
    rw [hz]
    rfl
  obtain ⟨B',hB'⟩ := (fderiv ℝ (traceMap m) (0,u)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hin)
  let B := B'.toContinuousLinearMap
  have htr : ContDiffAt ℝ ∞ (traceMap m) (0,u) := contDiffAt_fst.prodMk hs
  have hg : ContDiffAt ℝ ∞ (⇑B ∘ traceMap m) (0,u) := B.contDiff.contDiffAt.comp _ htr
  let I := ContinuousLinearEquiv.refl ℝ Patch
  have hI : HasFDerivAt (⇑B ∘ traceMap m) (I : Patch →L[ℝ] Patch) (0,u) := by
    apply (B.hasFDerivAt.comp _ (htr.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hB' v
  let e := hg.toOpenPartialHomeomorph _ hI (by simp)
  have hsrc : (0,u) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hI (by simp)
  obtain ⟨T,hT,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (e.open_source.mem_nhds hsrc)
  refine ⟨T,hT,V,hV,?_⟩
  intro t ht p hp q hq heq
  have h₀ : traceMap m (t,p) = traceMap m (t,q) := Prod.ext rfl heq
  have h₁ := e.injOn (hsub ⟨ht,hp⟩) (hsub ⟨ht,hq⟩) (congrArg B h₀)
  exact (Prod.mk.inj h₁).2

variable {S : Type*} [TopologicalSpace S] {f : ℝ → S → Pt}

/-- Rank and joint smoothness at the original time in ordinary
two-dimensional source coordinates, with arbitrary chart centres. -/
def RegularAtZero (f : ℝ → S → Pt) : Prop :=
  ∀ x, ∃ (p : Plane) (k : Plane → S), k p = x ∧ map k (𝓝 p) = 𝓝 x ∧
    ContDiffAt ℝ ∞ (onPatch f k) (0,p) ∧
    Function.Injective (fderiv ℝ (f 0 ∘ k) p)

theorem RegularAtZero.local_injective (h : RegularAtZero f) (x : S) :
    ∃ T ∈ 𝓝 (0 : ℝ), ∃ V ∈ 𝓝 x, ∀ t ∈ T, InjOn (f t) V := by
  obtain ⟨p,k,_,hk,hs,hi⟩ := h x
  obtain ⟨T,hT,V,hV,hj⟩ := local_trace_injective hs hi
  refine ⟨T,hT,k '' V,by rw [← hk]; exact image_mem_map hV,?_⟩
  rintro t ht _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact congrArg k (hj t ht hu hv he)

/-- The compact argument applies to any open set containing the initial
quadruple values, including the empty set. -/
theorem quadruples_near [CompactSpace S] (hf : Continuous (Function.uncurry f))
    (hr : RegularAtZero f) {D : Set World}
    (hD : ∀ X, ¬NoFourAt (f 0) X → D ∈ 𝓝 ((0 : ℝ),X)) :
    ∀ᶠ t in 𝓝 0, ∀ X, ¬NoFourAt (f t) X → (t,X) ∈ D := by
  let val := fun i (z : ℝ × (Fin 4 → S)) => f z.1 (z.2 i)
  have hval (i) : Continuous (val i) :=
    hf.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  let Good := {z : ℝ × (Fin 4 → S) | Function.Injective z.2 →
    (∀ i, val i z = val 0 z) → (z.1,val 0 z) ∈ D}
  have hgood (p : Fin 4 → S) : Good ∈ 𝓝 (0,p) := by
    by_cases hi : Function.Injective p
    · by_cases he : ∀ i, f 0 (p i) = f 0 (p 0)
      · have hn : ¬NoFourAt (f 0) (f 0 (p 0)) := fun h => h p hi he
        have hm : Tendsto (fun z : ℝ × (Fin 4 → S) => (z.1,val 0 z)) (𝓝 (0,p))
            (𝓝 (0,f 0 (p 0))) := (continuous_fst.prodMk (hval 0)).tendsto _
        exact mem_of_superset (hm (hD _ hn)) fun z hz _ _ => hz
      · obtain ⟨i,hi'⟩ := not_forall.mp he
        have hop := (isClosed_eq (hval i) (hval 0)).isOpen_compl
        have hm : (0,p) ∈ {z | val i z = val 0 z}ᶜ := hi'
        exact mem_of_superset (hop.mem_nhds hm) fun z hz _ h => (hz (h i)).elim
    · unfold Function.Injective at hi
      push Not at hi
      obtain ⟨i,j,he,hij⟩ := hi
      obtain ⟨T,hT,V,hV,hinj⟩ := hr.local_injective (p i)
      have h₁ : Tendsto (Prod.fst : ℝ × (Fin 4 → S) → ℝ) (𝓝 (0,p)) (𝓝 0) :=
        continuous_fst.tendsto _
      have h₂ (k : Fin 4) : Tendsto (fun z : ℝ × (Fin 4 → S) => z.2 k)
          (𝓝 (0,p)) (𝓝 (p k)) := ((continuous_apply k).comp continuous_snd).tendsto _
      have hV' : V ∈ 𝓝 (p j) := he ▸ hV
      refine mem_of_superset (inter_mem (h₁ hT) (inter_mem (h₂ i hV) (h₂ j hV'))) ?_
      rintro z ⟨ht,hi',hj'⟩ hzin hz
      exact (hij (hzin (hinj z.1 ht hi' hj' ((hz i).trans (hz j).symm)))).elim
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set (Fin 4 → S)) ⊆ interior Good := by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hgood p)
  obtain ⟨U,V,hU,_,hu,hv,hgood'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  filter_upwards [hU.eventually_mem (hu (mem_singleton _))] with t ht
  intro X hX
  by_contra h
  apply hX
  intro p hi hp
  have hg : (t,p) ∈ Good := interior_subset (hgood' ⟨ht,hv (mem_univ p)⟩)
  have hm : (t,f t (p 0)) ∈ D := hg hi (fun i => (hp i).trans (hp 0).symm)
  exact h ((hp 0) ▸ hm)

def UniqueEvent (f : ℝ → S → Pt) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∀ X, ¬NoFourAt (f t) X → t = 0 ∧ X = 0

omit [TopologicalSpace S] in
theorem Fibres.all {U : Fin 4 → Set S} {w : World} {P : Fin 4 → Prop}
    (hf : Fibres f U w P) (h : ¬NoFourAt (f w.1) w.2) : ∀ i, P i := by
  intro i
  by_contra hn
  apply h
  intro p hi hp
  choose k hk using fun j => hf.1 (p j) (hp j)
  have hki : Function.Injective k := by
    intro j l he
    apply hi
    exact (hf.2 (k l)).unique _ (he ▸ hk j) _ (hk l) (hp j) (hp l)
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hki i
  exact hn ((hf.2 _).iff.mpr ⟨_,hk j,hp j⟩)

theorem SourceEvent.unique [CompactSpace S] [T2Space S]
    {φ : Fin 4 → Plane → S} {A : World →L[ℝ] Levels}
    (h : SourceEvent f φ A) (hr : RegularAtZero f)
    (h0 : ∀ X, X ≠ 0 → NoFourAt (f 0) X) : UniqueEvent f := by
  obtain ⟨G,U,hG,_,_,_,_,hf⟩ := h.define_and_isolate
  obtain ⟨H,hH⟩ := smooth_inverse hG.zero hG.smooth hG.full rank_world
  let D := {w : World | Fibres f U w (fun i => G w i = 0) ∧ H (G w) = w}
  have hD : D ∈ 𝓝 (0 : World) := hf.and hH.left
  have hm (X) (hx : ¬NoFourAt (f 0) X) : D ∈ 𝓝 ((0 : ℝ), X) := by
    have he : X = 0 := by_contra fun hne => hx (h0 X hne)
    rw [he]
    exact hD
  filter_upwards [quadruples_near h.continuous hr hm] with t ht
  intro X hx
  have hi := ht X hx
  have hz : G (t,X) = 0 := funext (hi.1.all hx)
  have he : (t,X) = ((0 : ℝ),(0 : Pt)) := hi.2.symm.trans (by rw [hz,hH.inv_zero]; rfl)
  exact Prod.mk.inj he

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.quadruples_near
#print axioms ChartMovie.Crossing.SourceEvent.unique
