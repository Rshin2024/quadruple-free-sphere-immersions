import LobesCorrection

/-!
# A regular path relative to the complementary hemisphere

The relative set includes the closed band s ≤ 1/16 and both endpoint
slices. On a larger open set the formal solution is holonomic. The
parametric immersion h-principle keeps this relative set fixed and
gives a uniform C⁰ estimate on the remaining cap.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology Function Metric
open scoped ContDiff Manifold

variable {f g : S → V} {H : ℝ → S → Mat}

def linear (f g : S → V) (z : ℝ × S) := (1-z.1) • f z.2 + z.1 • g z.2

theorem linear_smooth (hf : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g) :
    ContMDiff Scene 𝓘(ℝ,V) ∞ (linear f g) := by
  have h : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ S) := contMDiff_fst
  exact (((contMDiff_const (c := (1:ℝ))).sub h).smul (hf.comp contMDiff_snd)).add
    (h.smul (hg.comp contMDiff_snd))

theorem linear_fixed {x : S} (h : f x = g x) (t : ℝ) : linear f g (t,x) = f x := by
  simp only [linear,← h,← add_smul,sub_add_cancel,one_smul]

def formal (hf : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
    (hs : Moving H) (hi : ∀ t, BundleMono (H t)) : HtpyFormalSol ImmRel :=
  { familyJoin (linear_smooth hf hg)
      (familyTwist (drop (oneJetExtSec ⟨unit,unit_smooth⟩)) (uncurry H) hs) with
    is_sol' := fun t x => inject_on_tangent (hi t) x }

def fixedRegion : Set (ℝ × S) :=
  (({0,1} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ {x | lat x ≤ 1/16})

theorem fixed_closed : IsClosed fixedRegion :=
  ((Set.Finite.isClosed (by simp : ({0,1} : Set ℝ).Finite)).prod isClosed_univ).union
    (isClosed_univ.prod (isClosed_le lat_cont continuous_const))

theorem relative_window :
    ((Iio (1/4:ℝ) ∪ Ioi (3/4)) ×ˢ (univ : Set S)) ∪
      (univ ×ˢ {x | lat x < 1/8}) ∈ 𝓝ˢ fixedRegion := by
  apply (((isOpen_Iio.union isOpen_Ioi).prod isOpen_univ).union
    (isOpen_univ.prod (isOpen_lt lat_cont continuous_const))).mem_nhdsSet.mpr
  rintro ⟨t,x⟩ (⟨ht,_⟩|⟨_,hx⟩)
  · left
    refine ⟨?_,mem_univ _⟩
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact .inl (by norm_num : (0:ℝ) < 1/4)
    exact .inr (by norm_num : 3/4 < (1:ℝ))
  · exact .inr ⟨mem_univ _,show lat x < 1/8 from
      lt_of_le_of_lt (show lat x ≤ 1/16 from hx) (by norm_num)⟩

theorem tangent_congr {x : S} (he : f =ᶠ[𝓝 x] g) :
    mvfderiv (𝓡 2) f x = mvfderiv (𝓡 2) g x := by
  change mfderiv (𝓡 2) 𝓘(ℝ,V) f x = mfderiv (𝓡 2) 𝓘(ℝ,V) g x
  exact he.mfderiv_eq

theorem formal_fixed (hf : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ g)
    (hs : Moving H) (hi : ∀ t, BundleMono (H t)) (h0 : Extends (H 0) f) (h1 : Extends (H 1) g)
    (he : ∀ x, lat x < 1/4 → f x = g x) (hh : ∀ t x, lat x ≤ 1/8 → H t x = H 0 x) :
    ∀ᶠ z : ℝ × S in 𝓝ˢ fixedRegion,
      (clocked (formal hf hg hs hi) z.1).toOneJetSec.IsHolonomicAt z.2 := by
  filter_upwards [relative_window] with z hz
  change mvfderiv (𝓡 2) (fun x => linear f g (smoothStep z.1,x)) z.2 =
    (H (smoothStep z.1) z.2).comp (mvfderiv (𝓡 2) unit z.2)
  rcases hz with ⟨hl|hr,_⟩|⟨_,hc⟩
  · rw [smoothStep.of_lt hl]
    simp only [linear,sub_zero,one_smul,zero_smul,add_zero]
    exact (h0 _).symm
  · rw [smoothStep.of_gt hr]
    simp only [linear,sub_self,zero_smul,zero_add,one_smul]
    exact (h1 _).symm
  · change lat z.2 < 1/8 at hc
    rw [hh _ _ hc.le,h0]
    apply tangent_congr
    filter_upwards [(lat_cont.tendsto z.2).eventually
      (eventually_lt_nhds (show lat z.2 < 1/4 by linarith))] with x hx
    exact linear_fixed (he _ hx) _

theorem relative_regular (hf : Immersion (𝓡 2) 𝓘(ℝ,V) f ∞)
    (hg : Immersion (𝓡 2) 𝓘(ℝ,V) g ∞)
    (he : ∀ x, lat x < 1/4 → f x = g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℝ → S → V, Regular (fun t => coordinates ∘ J t) ∧ J 0 = f ∧ J 1 = g ∧
      (∀ t x, lat x ≤ 1/16 → J t x = f x) ∧
      (∀ t x, dist (J t x) (linear f g (smoothStep t,x)) ≤ ε) := by
  obtain ⟨H,hs,hi,h0,h1,hh⟩ := relative_field hf hg he
  have hd : Module.finrank ℝ P < Module.finrank ℝ V := by simp [P,V]
  have hp := immersionRel_satisfiesHPrincipleWith (𝓡 2) S 𝓘(ℝ,V) V 𝓘(ℝ,ℝ) ℝ
    (ε := fun _ => ε) hd fixed_closed (fun _ => hε) continuous_const
  obtain ⟨J,hJ,hfixed,hclose,hsol⟩ := hp.bs (clocked (formal hf.contMDiff hg.contMDiff hs hi))
    (formal_fixed hf.contMDiff hg.contMDiff hs hi h0 h1 he hh)
  have eq (t : ℝ) (x : S) (hz : (t,x) ∈ fixedRegion) :
      J t x = linear f g (smoothStep t,x) :=
    hfixed.forall_mem principal_le_nhdsSet (t,x) hz
  have hj (t : ℝ) : Immersion (𝓡 2) 𝓘(ℝ,V) (J t) ∞ :=
    ⟨hJ.uncurry_left 𝓘(ℝ,ℝ) (𝓡 2) 𝓘(ℝ,V) t,hsol t⟩
  refine ⟨J,⟨(coordinates.contMDiff (n := ∞)).comp hJ,fun t => immersion_to_coords _ (hj t)⟩,
    ?_,?_,?_,hclose⟩
  · funext x
    rw [eq 0 x (.inl ⟨by simp,mem_univ _⟩),smoothStep.zero]
    simp [linear]
  · funext x
    rw [eq 1 x (.inl ⟨by simp,mem_univ _⟩),smoothStep.one]
    simp [linear]
  · intro t x hx
    exact (eq t x (.inr ⟨mem_univ _,hx⟩)).trans (linear_fixed (he x (by linarith)) _)

end SphereQ.Lobes
