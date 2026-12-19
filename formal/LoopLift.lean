import LoopAtom
import Lift
import GP

/-!
# Lifting a time-dependent field, uniformly over the sphere

Pull the family back by a bounded smooth clock. Transport along the
parameter interval uses only compactness of [0,1] times the sphere.
A continuous unit lift is smooth locally because it has a fixed sign
relative to a nonzero smooth column near each point.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open Lifting (OnLine transport transport_ne unit_on_line)

variable {A B : ℝ → S → LineMap}

def Lifted (A : ℝ → S → LineMap) : Prop :=
  ∃ q : QuaternionPath, Continuous (uncurry q) ∧ ∀ t x, OnLine (A t x) (q t x)

theorem Lifted.move (h : Lifted A) (hs : Continuous (uncurry B))
    (ha : ∀ t x, SpinLines (A t x)) (he : ∀ t x, Lifting.Linked (A t x) (B t x)) :
    Lifted B := by
  obtain ⟨q,hq,hu⟩ := h
  let g := fun z : ℝ × S => transport (B z.1 z.2) (q z.1 z.2)
  have hg : Continuous g :=
    hs.clm_apply ((ContinuousLinearMap.adjoint.continuous.comp hs).clm_apply hq)
  have hn (z : ℝ × S) : g z ≠ 0 := transport_ne (he _ _) (ha _ _) (hu _ _)
  refine ⟨fun t x => Lifting.unit (g (t,x)),continuous_iff_continuousAt.mpr ?_,
    fun t x => unit_on_line (hn (t,x))⟩
  intro z
  exact (Lifting.unit_smooth (hn z)).continuousAt.comp hg.continuousAt

def slideLines (A : ℝ → S → LineMap) (s t : ℝ) (x : S) :=
  A (s*Real.smoothTransition t) x

theorem along_lift (hs : Continuous (uncurry A)) (ha : ∀ t x, SpinLines (A t x))
    (h0 : ∀ x y, A 0 x = A 0 y) : Lifted (slideLines A 1) := by
  have hfirst : Lifted (slideLines A 0) := by
    obtain ⟨v,hv⟩ := (ha 0 GP.anchor).1
    refine ⟨fun _ _ => Lifting.unit (A 0 GP.anchor v),continuous_const,?_⟩
    intro t x
    rw [slideLines,zero_mul,h0 x GP.anchor]
    exact unit_on_line hv
  have hcont (s : ℝ) : Continuous (uncurry (slideLines A s)) :=
    hs.comp ((continuous_const.mul (Real.smoothTransition.continuous.comp continuous_fst)).prodMk
      continuous_snd)

  have he (s : ℝ) : ∀ᶠ r in 𝓝 s, ∀ t x, Lifting.Linked (slideLines A s t x)
      (slideLines A r t x) := by
    have h : ∀ᶠ r in 𝓝 s, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set S),
        Lifting.Linked (A (s*z.1) z.2) (A (r*z.1) z.2) := by
      apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
      intro z _
      obtain ⟨v,hv⟩ := (ha (s*z.1) z.2).1
      have h₁ : Continuous (fun p : ℝ × ℝ × S => A (s*p.2.1) p.2.2 v) :=
        (hs.comp ((continuous_const.mul continuous_snd.fst).prodMk continuous_snd.snd)).clm_apply
          continuous_const
      have h₂ : Continuous (fun p : ℝ × ℝ × S => A (p.1*p.2.1) p.2.2 v) :=
        (hs.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)).clm_apply
          continuous_const
      have hn : ⟪A (s*z.1) z.2 v,A (s*z.1) z.2 v⟫ ≠ 0 := mt inner_self_eq_zero.mp hv
      filter_upwards [((h₁.inner h₂).continuousAt (x:=(s,z))).eventually_ne hn] with p hp
      exact ⟨v,v,hp⟩
    exact h.mono fun _ hr t x => hr (Real.smoothTransition t,x)
      ⟨ChartMovie.unit_step _,mem_univ _⟩
  let R := fun s r => Lifted (slideLines A s) ↔ Lifted (slideLines A r)
  have hnear : ∀ s ∈ (univ:Set ℝ), ∀ᶠ r in 𝓝[univ] s, R s r := by
    intro s _
    rw [nhdsWithin_univ]
    filter_upwards [he s] with r hr
    exact ⟨fun h => h.move (hcont r) (fun _ _ => ha _ _) hr,
      fun h => h.move (hcont s) (fun _ _ => ha _ _) (fun t x => (hr t x).symm)⟩
  exact (isPreconnected_univ.induction₂ R hnear (fun _ _ _ _ _ _ h k => Iff.trans h k)
    (fun _ _ _ _ h => Iff.symm h) (mem_univ 0) (mem_univ 1)).mp hfirst

theorem path_lift_smooth {q : QuaternionPath}
    (hs : ContMDiff Scene 𝓘(ℝ,LineMap) ∞ (uncurry A)) (ha : ∀ t x, SpinLines (A t x))
    (hc : Continuous (uncurry q)) (hu : ∀ t x, OnLine (A t x) (q t x)) :
    ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q) := by
  rintro ⟨t,x⟩
  obtain ⟨v,hv⟩ := (hu t x).1
  let f := fun z : ℝ × S => A z.1 z.2 v
  have hf : ContMDiff Scene 𝓘(ℝ,W) ∞ f := hs.clm_apply contMDiff_const
  have hn : f (t,x) ≠ 0 := hv.trans_ne (hu t x).ne
  have hg : ContMDiffAt Scene 𝓘(ℝ,W) ∞ (Lifting.unit ∘ f) (t,x) :=
    (Lifting.unit_smooth hn).contMDiffAt.comp _ (hf _)
  have he : (Lifting.unit ∘ f) (t,x) = q t x := by simp [f,hv,Lifting.unit,(hu t x).2]
  have hne : uncurry q (t,x) ≠ -(Lifting.unit ∘ f) (t,x) := by
    rw [he]
    intro h
    have hz : (2 : ℝ) • q t x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero];exact h
    exact (hu t x).ne ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  apply hg.congr_of_eventuallyEq
  filter_upwards [(hf.continuous.continuousAt (x:=(t,x))).eventually_ne hn,
    (hc.continuousAt.ne_iff_eventually_ne hg.continuousAt.neg).mp hne] with z hz hn'
  exact ((hu z.1 z.2).eq_or_neg (unit_on_line (v:=v) hz) (ha _ _)).resolve_right hn'

theorem smooth_lift (hA : ContMDiff Scene 𝓘(ℝ,LineMap) ∞ (uncurry A))
    (hr' : ∀ t x, SpinLines (A t x)) (hc : ∀ x y, A 0 x = A 0 y) :
    ∃ q : QuaternionPath, ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q) ∧
      (∀ t x, OnLine (A (Real.smoothTransition t) x) (q t x)) := by
  have h := along_lift hA.continuous hr' hc
  have h₁ : slideLines A 1 = fun t => A (Real.smoothTransition t) := by
    funext t x; simp [slideLines]
  rw [h₁] at h
  obtain ⟨q,hq,hu⟩ := h
  have hh : ContMDiff Scene Scene ∞ (fun z : ℝ × S => (Real.smoothTransition z.1,z.2)) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h₂ := path_lift_smooth (A:=fun t => A (Real.smoothTransition t)) (hA.comp hh)
    (fun _ _ => hr' _ _) hq hu
  exact ⟨q,h₂,hu⟩

theorem pick_reg {R : ℝ → S → Mat} (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry R)) :
    ContMDiff Scene 𝓘(ℝ,LineMap) ∞ (uncurry (fun t x => pick (R t x))) :=
  pick_smooth.contMDiff.comp hs

theorem lift_rotations {R : ℝ → S → Mat}
    (hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry R)) (hr : ∀ t x, Rot (R t x))
    (he : ∀ x, R 0 x = ContinuousLinearMap.id ℝ V) :
    ∃ q : QuaternionPath, ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q) ∧
      (∀ t x, ‖q t x‖ = 1) ∧ (∀ t x, spin (q t x) = R (Real.smoothTransition t) x) := by
  let A := fun t x => pick (R t x)
  have hA : ContMDiff Scene 𝓘(ℝ,LineMap) ∞ (uncurry A) := pick_reg hs
  have hr' : ∀ t x, SpinLines (A t x) := fun t x => pick_lines (hr t x)
  have hc : ∀ x y, A 0 x = A 0 y := by intro x y;simp [A,he]
  obtain ⟨q,h₂,hu⟩ := smooth_lift hA hr' hc
  exact ⟨q,h₂,fun t x => (hu t x).2,fun t x => spin_pick (hr _ _) (hu t x).1 (hu t x).2⟩

end SphereQ.Loops
end
