import SmaleData
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Connected.Basic

/-!
# Transporting a unit vector in a smooth family of real lines

For two nonorthogonal image lines the operator B B* takes any unit vector
on the first line to a nonzero vector on the second. This works even when
B itself vanishes on its own image. On a compact parameter set the same
transport works simultaneously at nearby times.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SphereQ.Lifting

def unit (v : W) : W := ‖v‖⁻¹ • v

def OnLine (A : LineMap) (q : W) : Prop := q ∈ range A ∧ ‖q‖ = 1

def Linked (A B : LineMap) : Prop := ∃ u v : W, ⟪A u,B v⟫ ≠ 0

def transport (B : LineMap) (q : W) : W := B (ContinuousLinearMap.adjoint B q)

variable {A B : LineMap} {u v : W}

theorem unit_smooth (hv : v ≠ 0) : ContDiffAt ℝ ∞ unit v := by
  have h : ContDiffAt ℝ ∞ (id : W → W) v := contDiffAt_id
  exact ((h.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul h

theorem unit_on_line (hv : A v ≠ 0) : OnLine A (unit (A v)) := by
  refine ⟨⟨‖A v‖⁻¹ • v,map_smul _ _ _⟩,?_⟩
  rw [unit,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem OnLine.ne (h : OnLine A u) : u ≠ 0 :=
  norm_ne_zero_iff.mp (h.2.trans_ne one_ne_zero)

theorem OnLine.neg (h : OnLine A u) : OnLine A (-u) := by
  obtain ⟨v,rfl⟩ := h.1
  exact ⟨⟨-v,map_neg _ _⟩, by rw [norm_neg,h.2]⟩

theorem OnLine.eq_or_neg (hu : OnLine A u) (hv : OnLine A v) (hA : SpinLines A) :
    u = v ∨ u = -v := by
  obtain ⟨x,rfl⟩ := hu.1
  obtain ⟨y,rfl⟩ := hv.1
  obtain ⟨r,hr⟩ := hA.2 y x hv.ne
  have hn := hu.2
  rw [hr,norm_smul,Real.norm_eq_abs,hv.2,mul_one] at hn
  rcases (abs_eq zero_le_one).mp hn with rfl|rfl <;> simp [hr]

theorem Linked.symm (h : Linked A B) : Linked B A := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨v,u,by rw [real_inner_comm]; exact h⟩

theorem transport_ne (h : Linked A B) (hA : SpinLines A) (hu : OnLine A u) :
    transport B u ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨v,rfl⟩ := hu.1
  obtain ⟨r,hr⟩ := hA.2 v x hu.ne
  intro hz
  have hzero : ContinuousLinearMap.adjoint B (A v) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (congrArg (fun z : W => ⟪A v,z⟫) hz).trans (inner_zero_right _)
  apply hxy
  rw [hr,real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_left,hzero,
    inner_zero_left,mul_zero]

def HasLiftOn (A : S → LineMap) (K : Set S) : Prop :=
  ∃ q : S → W, ContinuousOn q K ∧ ∀ x ∈ K, OnLine (A x) (q x)

theorem HasLiftOn.transfer {A B : S → LineMap} {K : Set S}
    (ha : HasLiftOn A K) (hs : ContinuousOn B K)
    (hA : ∀ x ∈ K, SpinLines (A x)) (h : ∀ x ∈ K, Linked (A x) (B x)) :
    HasLiftOn B K := by
  obtain ⟨q,hq,hu⟩ := ha
  let g := fun x => transport (B x) (q x)
  have hg : ContinuousOn g K :=
    hs.clm_apply ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hs).clm_apply hq)
  have hn (x) (hx : x ∈ K) : g x ≠ 0 := transport_ne (h x hx) (hA x hx) (hu x hx)
  refine ⟨unit ∘ g,?_,fun x hx => unit_on_line (hn x hx)⟩
  intro x hx
  exact (unit_smooth (hn x hx)).continuousAt.comp_continuousWithinAt (hg x hx)

theorem linked_near {K : Set S} (hK : IsCompact K) {F : ℝ → S → LineMap}
    (hs : ∀ t x, x ∈ K → ContinuousAt (uncurry F) (t,x))
    (hF : ∀ t x, x ∈ K → SpinLines (F t x)) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, Linked (F t x) (F s x) := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨v,hv⟩ := (hF t x hx).1
  have h₁ : ContinuousAt (fun z : ℝ × S => F t z.2 v) (t,x) :=
    ((hs t x hx).comp (x := (t,x)) (g := uncurry F) (f := fun z : ℝ × S => (t,z.2))
      (continuousAt_const.prodMk continuousAt_snd)).clm_apply continuousAt_const
  have h₂ : ContinuousAt (fun z : ℝ × S => F z.1 z.2 v) (t,x) :=
    (hs t x hx).clm_apply continuousAt_const
  have hn : ⟪F t x v,F t x v⟫ ≠ 0 := mt inner_self_eq_zero.mp hv
  filter_upwards [(h₁.inner h₂).eventually_ne hn] with z hz
  exact ⟨v,v,hz⟩

/-- Existence of a continuous lift persists along a family. Only
continuity near the compact set is used. -/
theorem along_family {K : Set S} (hK : IsCompact K) {F : ℝ → S → LineMap}
    (hs : ∀ t x, x ∈ K → ContinuousAt (uncurry F) (t,x))
    (hF : ∀ t x, x ∈ K → SpinLines (F t x))
    (h0 : HasLiftOn (F 0) K) : HasLiftOn (F 1) K := by
  let R := fun t s => HasLiftOn (F t) K ↔ HasLiftOn (F s) K
  have hc (t : ℝ) : ContinuousOn (F t) K := by
    intro x hx
    exact ((hs t x hx).comp (f := fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hnear : ∀ t ∈ (univ : Set ℝ), ∀ᶠ s in 𝓝[univ] t, R t s := by
    intro t _
    rw [nhdsWithin_univ]
    filter_upwards [linked_near hK hs hF t] with s hl
    exact ⟨fun h => h.transfer (hc s) (hF t) hl,
      fun h => h.transfer (hc t) (hF s) (fun x hx => (hl x hx).symm)⟩
  have h := isPreconnected_univ.induction₂ R hnear
    (fun _ _ _ _ _ _ h k => Iff.trans h k) (fun _ _ _ _ h => Iff.symm h)
    (mem_univ 0) (mem_univ 1)
  exact h.mp h0

/-- A continuous unit lift of smooth image lines is automatically
smooth. A fixed nonzero column normalized at the centre has the correct
sign throughout a neighbourhood. -/
theorem lift_smooth {A : S → LineMap} {q : S → W}
    (hs : ContMDiff (𝓡 2) 𝓘(ℝ,LineMap) ∞ A) (ha : ∀ x, SpinLines (A x))
    (hc : Continuous q) (hu : ∀ x, OnLine (A x) (q x)) :
    ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q := by
  intro x
  obtain ⟨v,hv⟩ := (hu x).1
  let f := fun y => A y v
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ f := hs.clm_apply contMDiff_const
  have hn : f x ≠ 0 := hv.trans_ne (hu x).ne
  have hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,W) ∞ (unit ∘ f) x :=
    (unit_smooth hn).contMDiffAt.comp _ (hf x)
  have he : (unit ∘ f) x = q x := by simp [f,hv,unit,(hu x).2]
  have hne : q x ≠ -(unit ∘ f) x := by
    rw [he]
    intro h
    have hz : (2 : ℝ) • q x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h
    exact (hu x).ne ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  apply hg.congr_of_eventuallyEq
  filter_upwards [(hf.continuous.continuousAt (x := x)).eventually_ne hn,
    (hc.continuousAt.ne_iff_eventually_ne hg.continuousAt.neg).mp hne] with y hy hn'
  exact ((hu y).eq_or_neg (unit_on_line (v := v) hy) (ha y)).resolve_right hn'

end SphereQ.Lifting
end
#print axioms SphereQ.Lifting.along_family
#print axioms SphereQ.Lifting.lift_smooth
