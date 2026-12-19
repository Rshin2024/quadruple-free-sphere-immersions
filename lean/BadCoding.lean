import Pasting

/-!
# Why an isolated coding alone cannot guarantee smooth pasting

The source consists of the four entire parameter planes. Exchange only the
first two retained origins, using the same permutation at every time. Both
map to zero in the baseline. Every code occurs exactly once, and every
substituted slice has precisely the intended image and no quadruples.
Nevertheless the substituted map on plane zero fails to be continuous.

This tests a weakening of C8. The exchange is not a system of source charts
of the kind used there.
-/
noncomputable section
open Set Filter MarkedDisks
open scoped Classical ContDiff Topology

namespace ChartMovie.Pasting.BadCoding

variable {a : Fin 3 → ℝ} {L η t : ℝ}

def exchange : Equiv.Perm Planes := Equiv.swap (.inl (0,0)) (.inl (1,0))

def code (x : Planes) : Option Planes := some (exchange x)

theorem coverage (p : Planes) : ∃! x, code x = some p := by
  refine ⟨exchange.symm p, congrArg some (exchange.apply_symm_apply p), ?_⟩
  intro x hx
  exact exchange.injective ((Option.some.inj hx).trans (exchange.apply_symm_apply p).symm)

theorem preserves_baseline (a : Fin 3 → ℝ) (L t : ℝ) (x : Planes) :
    baseline a L t (exchange x) = baseline a L t x := by
  unfold exchange
  by_cases h₀ : x = .inl (0,0)
  · rw [h₀, Equiv.swap_apply_left]
    rfl
  by_cases h₁ : x = .inl (1,0)
  · rw [h₁, Equiv.swap_apply_right]
    rfl
  rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]

/-- Outside the region a baseline quadruple would persist in the complete
movie, contradicting its independently proved multiplicity bound. -/
theorem isolated (hL : 0 < L) (he : widthOK L η) (ha : signOK a) (t : ℝ) :
    Isolated (baseline a L t) id code a L t := by
  refine ⟨Function.injective_id, ?_, ?_, ?_, ?_⟩
  · intro x y p hx hy
    exact exchange.injective (Option.some.inj (hx.trans hy.symm))
  · intro x p hx
    rw [← Option.some.inj hx]
    exact (preserves_baseline a L t x).symm
  · intro x hx
    cases hx
  · intro y hy p hd hp
    apply no_four ha hL he t p hd y
    intro i
    by_contra hne
    have hchange : complete hL he a t (p i) ≠ baseline a L t (p i) :=
      fun h => hne (h.trans (hp i))
    exact hy ⟨_, (compact_change ha hL he t _ hchange).1, hp i⟩

/-- The original four parametrizations are themselves regular. -/
theorem baseline_regular (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    (∀ i, RegularSheet (first (baseline a L) i)) ∧ RegularSheet (last (baseline a L)) := by
  constructor
  · intro i
    have hr := first_regular hL he a i
    have h : RegularSheet (fun _ => first (complete hL he a) i 0) :=
      ⟨hr.smooth.comp (f := fun z : ℝ × Plane => ((0 : ℝ),z.2))
        (contDiff_const.prodMk contDiff_snd), fun _ => hr.inj 0, fun _ => hr.rank 0⟩
    have hz : first (complete hL he a) i 0 = original i :=
      (MarkedRound.family hL (fine he)).before le_rfl i
    rw [hz] at h
    exact h
  refine ⟨coordMap.contDiff.comp (standard_smooth ha L), ?_, ?_⟩
  · intro t p q h
    exact congrArg Prod.fst (flatChart_injective ha (FourDisk.coords_injective h))
  intro t p
  have hs : ContDiff ℝ ∞ (standard a L t) := (standard_smooth ha L).comp
    (f := fun q : Plane => (t,q)) (contDiff_const.prodMk contDiff_id)
  change Function.Injective (fderiv ℝ (⇑coordMap ∘ standard a L t) p)
  rw [fderiv_comp p coordMap.differentiableAt (hs.differentiable (by simp) p), coordMap.fderiv]
  exact FourDisk.coords_injective.comp (standard_rank ha L t p)

def substituted (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) : Event :=
  fun t => paste (baseline a L t) id code (complete hL he a t)

theorem same_image (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ) (t : ℝ) :
    range (substituted hL he a t) = range (complete hL he a t) := by
  change range (complete hL he a t ∘ exchange) = _
  rw [Set.range_comp, exchange.surjective.range_eq, image_univ]

theorem graph_time (L : ℝ) : ∃ T ∈ Ioo (0 : ℝ) 1, rise L T = L/100 ∧ turn T = 0 := by
  obtain ⟨T,hT,hv⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    Real.smoothTransition.continuous.continuousOn
    (show (1 : ℝ)/100 ∈ Ioo (Real.smoothTransition 0) (Real.smoothTransition 1) by
      norm_num [Real.smoothTransition.zero, Real.smoothTransition.one])
  refine ⟨T,hT,?_,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hT.2.le)⟩
  rw [rise,hv]
  ring

/-- The moving cutoff is still flat at the old origins. -/
theorem origin (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (hs : rise L t ∈ Ioc 0 (L/100)) (ht : turn t = 0) (i : Fin 3) :
    first (complete hL he a) i t 0 = place i (rise L t) 0 0 := by
  let D := MarkedRound.family hL (fine he)
  have hq : ‖(0 : Plane) - center (rise L t)‖^2 / (L/10)^2 ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (L/10)^2)).mpr
    rw [zero_sub, norm_neg, plane_norm, center_apply, center_apply]
    linarith [(sq_le_sq₀ hs.1.le (by positivity)).mpr hs.2, sq_nonneg L]
  change D.patch (rise L t) (turn t) i 0 = _
  rw [ht,D.graph_formula,D.cut.plateau _ hq,mul_one]
  rfl

theorem discontinuity (hL : 0 < L) (he : widthOK L η) (a : Fin 3 → ℝ)
    (hs : rise L t ∈ Ioc 0 (L/100)) (ht : turn t = 0) :
    first (substituted hL he a) 0 t 0 = (0,rise L t,0) ∧
    Tendsto (first (substituted hL he a) 0 t) (𝓝[≠] 0) (𝓝 (rise L t,0,0)) ∧
    ¬ ContinuousAt (first (substituted hL he a) 0 t) 0 := by
  have hv : first (substituted hL he a) 0 t 0 = (0,rise L t,0) := by
    change complete hL he a t (exchange (.inl (0,0))) = _
    rw [exchange,Equiv.swap_apply_left]
    exact origin hL he a hs ht 1
  have hagree : first (complete hL he a) 0 t =ᶠ[𝓝[≠] 0] first (substituted hL he a) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp' : p ≠ 0 := mem_compl_singleton_iff.mp hp
    change complete hL he a t (.inl (0,p)) = complete hL he a t (exchange (.inl (0,p)))
    rw [exchange,Equiv.swap_apply_of_ne_of_ne (by simp [hp']) (by simp)]
  have hc : Continuous (first (complete hL he a) 0 t) :=
    (first_regular hL he a 0).smooth.continuous.comp
      (f := fun p : Plane => (t,p)) (continuous_const.prodMk continuous_id)
  have hlim : Tendsto (first (substituted hL he a) 0 t) (𝓝[≠] 0) (𝓝 (rise L t,0,0)) := by
    have h₀ : first (complete hL he a) 0 t 0 = (rise L t,0,0) := origin hL he a hs ht 0
    rw [← h₀]
    exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hagree
  refine ⟨hv,hlim,?_⟩
  intro h
  have eq := tendsto_nhds_unique hlim (h.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hv] at eq
  exact hs.1.ne' (congrArg Prod.fst eq)

/-- A single time-independent, bijective coding of all four planes meets
every isolation hypothesis at every time. Even with regular input sheets
and the genuine local comparison, a substituted sheet is discontinuous. -/
theorem counterexample (hL : 0 < L) (he : widthOK L η) (ha : signOK a) :
    (∀ i, RegularSheet (first (baseline a L) i)) ∧ RegularSheet (last (baseline a L)) ∧
    (∀ p, ∃! x, code x = some p) ∧
    (∀ t, Isolated (baseline a L t) id code a L t) ∧
    (∀ t, range (substituted hL he a t) = range (complete hL he a t)) ∧
    (∀ t y, NoFourAt (substituted hL he a t) y) ∧
    ∃ T ∈ Ioo (0 : ℝ) 1, rise L T = L/100 ∧ turn T = 0 ∧
      ¬ ContinuousAt (first (substituted hL he a) 0 T) 0 := by
  obtain ⟨hr,hl⟩ := baseline_regular hL he ha
  obtain ⟨T,hT,hs,ht⟩ := graph_time L
  have hpos : rise L T ∈ Ioc 0 (L/100) := ⟨by rw [hs]; positivity,hs.le⟩
  exact ⟨hr,hl,coverage,isolated hL he ha,same_image hL he a,
    fun t => Pasting.actual (isolated hL he ha t) hL he ha,
    T,hT,hs,ht,(discontinuity hL he a hpos ht).2.2⟩

end ChartMovie.Pasting.BadCoding
end
#print axioms ChartMovie.Pasting.BadCoding.isolated
#print axioms ChartMovie.Pasting.BadCoding.discontinuity
#print axioms ChartMovie.Pasting.BadCoding.counterexample
