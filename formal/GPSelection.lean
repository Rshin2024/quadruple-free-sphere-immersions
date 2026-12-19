import GPWarp
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Distinct times and independence of every spatial triple

A single small linear form suffices. For distinct event values we
separate their new times. For each event we also require the four
inverse conormal axes to have nonzero components in the new time
direction. These conditions exclude only finitely many affine
hyperplanes of the space of linear forms.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.GP

def readTime (b : Tilt) : World →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ Y + b.comp (ContinuousLinearMap.snd ℝ ℝ Y)

theorem readTime_apply (b : Tilt) (w : World) : readTime b w = w.1 + b w.2 := rfl

/-- Avoid a finite list of nontrivial affine equations while remaining
in any prescribed neighbourhood of zero. -/
theorem choose_tilt {I : Type} [Finite I] (v : I → World) (hv : ∀ i, v i ≠ 0)
    {P : Tilt → Prop} (hP : ∀ᶠ b in 𝓝 0, P b) :
    ∃ b : Tilt, P b ∧ ∀ i, readTime b (v i) ≠ 0 := by
  let u := fun i => if (v i).1 = 0 then (v i).2 else ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have hu (i) : u i ≠ 0 := by
    unfold u
    split
    · rename_i h
      exact fun h' => hv i (Prod.ext h h')
    · simp
  obtain ⟨ℓ,hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) u hu
  let b := ℓ.toContinuousLinearMap
  have ht : Tendsto (fun r : ℝ => r • b) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r • b) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, readTime (r • b) (v i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : (v i).1 = 0
    · have hn : b (v i).2 ≠ 0 := by
        have hn' := hℓ i
        rw [show u i = (v i).2 by simp [u,hi]] at hn'
        exact hn'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [readTime_apply,hi,zero_add,smul_apply,smul_eq_mul]
      exact mul_ne_zero (ne_of_gt (show 0 < r from hr)) hn
    · have hc : Continuous (fun d : Tilt => readTime d (v i)) :=
        continuous_const.add (continuous_id.clm_apply continuous_const)
      have hn : readTime 0 (v i) ≠ 0 := by simpa [readTime_apply] using hi
      exact ht.eventually (hc.continuousAt.eventually_ne hn)
  obtain ⟨r,h₁,h₂⟩ := ((ht.eventually hP).and hh).exists
  exact ⟨r • b,h₁,h₂⟩

/-- The auxiliary coordinate change used to express clock conditions
as ordinary linear equations on spacetime vectors. -/
def scaled (w : World) : World := (w.1,weighted w)

theorem scaled_smooth : ContDiff ℝ ∞ scaled := contDiff_fst.prodMk weighted_smooth

theorem scaled_inj {w w' : World} (ht : w.1 ∈ Ioo (0 : ℝ) 1)
    (he : scaled w = scaled w') : w = w' := by
  obtain ⟨t,x⟩ := w
  obtain ⟨s,y⟩ := w'
  change (t,cutoff t • x) = (s,cutoff s • y) at he
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  exact Prod.ext rfl (smul_right_injective _ (cutoff_pos ht).ne' hh)

theorem weighted_spatial (w : World) (x : Y) :
    fderiv ℝ weighted w (0,x) = cutoff w.1 • x := by
  let j := ContinuousLinearMap.inr ℝ ℝ Y
  have hj : HasFDerivAt (fun y : Y => (w.1,y)) j w.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := (weighted_smooth.differentiable (by simp) w).hasFDerivAt.comp w.2 hj
  exact DFunLike.congr_fun
    (he.unique ((hasFDerivAt_id (𝕜 := ℝ) w.2).const_smul (cutoff w.1))) x

theorem scaled_rank {w : World} (ht : w.1 ∈ Ioo (0 : ℝ) 1) :
    Injective (fderiv ℝ scaled w) := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).prodMk
    (weighted_smooth.differentiable (by simp) w).hasFDerivAt
  unfold scaled
  rw [hd.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,x⟩ h
  change (s,fderiv ℝ weighted w (s,x)) = (0,0) at h
  obtain ⟨rfl,hx⟩ := Prod.mk.inj h
  rw [weighted_spatial] at hx
  rw [(smul_eq_zero.mp hx).resolve_left (cutoff_pos ht).ne']
  rfl

theorem warp_time (b : Tilt) (w v : World) :
    (fderiv ℝ (warp b) w v).1 = readTime b (fderiv ℝ scaled w v) := by
  have h₁ := ((warp_smooth b).differentiable (by simp) w).hasFDerivAt.fst
  have h₂ := (readTime b).hasFDerivAt.comp w
    (scaled_smooth.differentiable (by simp) w).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) v

def Directions (b : Tilt) (w : World) (A : World →L[ℝ] Levels) : Prop :=
  ∀ i : Fin 4, ∃ v, A v = Pi.single i 1 ∧ (fderiv ℝ (warp b) w v).1 ≠ 0

structure Prepared (F : Movie) (b : Tilt) : Prop where
  safe : Safe F b
  separated : InjOn (clock b) (events F)
  frames : ∀ w ∈ events F, ∃ p A, Coincidence (F w.1) p w.2 ∧
    Independent F w.1 p A ∧ Directions b w A

variable {F : Movie}

theorem Stage.choices (h : Stage F) (w : ↥(events F)) :
    ∃ (p : Fin 4 → S) (A : World →L[ℝ] Levels) (v : Fin 4 → World),
      Coincidence (F w.val.1) p w.val.2 ∧ Independent F w.val.1 p A ∧
        ∀ i, A (v i) = Pi.single i 1 := by
  obtain ⟨p,hp⟩ := w.property.2
  obtain ⟨A,hA⟩ := h.independent w.property.1 hp
  have hs : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank_world
      (f := A.toLinearMap)).mp hA.1
  choose v hv using fun i : Fin 4 => hs (Pi.single i 1)
  exact ⟨p,A,v,hp,hA,hv⟩

theorem Stage.prepare (h : Stage F) {P : Tilt → Prop} (hP : ∀ᶠ b in 𝓝 0, P b) :
    ∃ b : Tilt, P b ∧ Prepared F b := by
  let E := ↥(events F)
  have : Finite E := h.events_finite.to_subtype
  choose p A v hp hA hv using h.choices
  have ht (w : E) : w.val.1 ∈ Ioo (0 : ℝ) 1 := h.interior_time w.property.1 (hp w)
  let Pairs := {s : E × E // s.1 ≠ s.2}
  let d : Pairs ⊕ (E × Fin 4) → World :=
    Sum.elim (fun s => scaled s.val.1.val - scaled s.val.2.val)
      (fun z => fderiv ℝ scaled z.1.val (v z.1 z.2))
  have hd : ∀ i, d i ≠ 0 := by
    rintro (s|⟨w,i⟩)
    · exact sub_ne_zero.mpr (fun he => s.property (Subtype.ext (scaled_inj (ht _) he)))
    · have hn : v w i ≠ 0 := by
        intro hz
        have he := congrFun (hv w i) i
        rw [hz,map_zero,Pi.single_eq_same] at he
        exact zero_ne_one he
      exact fun he => hn (scaled_rank (ht w) (he.trans (map_zero _).symm))
  obtain ⟨b,⟨hb,hs⟩,hne⟩ := choose_tilt d hd (hP.and (safe_near h.regular.1))
  refine ⟨b,hb,hs,?_,?_⟩
  · intro x hx y hy he
    by_contra hxy
    have hn := hne (.inl ⟨(⟨x,hx⟩,⟨y,hy⟩),fun h' => hxy (congrArg Subtype.val h')⟩)
    change readTime b (scaled x - scaled y) ≠ 0 at hn
    exact hn ((map_sub _ _ _).trans (sub_eq_zero.mpr he))
  · intro w hw
    let z : E := ⟨w,hw⟩
    refine ⟨p z,A z,hp z,hA z,fun i => ⟨v z i,hv z i,?_⟩⟩
    rw [warp_time]
    exact hne (.inr (z,i))

end SphereQ.GP
end
#print axioms SphereQ.GP.Stage.prepare
