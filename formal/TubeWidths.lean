import TubeRouting

/-!
# Simultaneous uniform bounds

A compactness argument on all labeled station intervals keeps the tube
charts regular, clear of the protected assembly and inside the allowed
target. Combine this with the routing estimate. Four positive widths
can then be chosen independently below one threshold.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedRound (Sizes)

variable {L r : ℝ} {F : Movie} {u : U} {W : Width}

def OnAxis (D : Data F u L) (i : J) (t q : ℝ) (v : P) : Prop :=
  Injective (fderiv ℝ (D.tube i t) (q,v)) ∧ D.tube i t (q,v) ∈ u ∧
    (q < L/10 ∨ (L/12)^2 < normSq ((D.ambient t).toLocal (D.tube i t (q,v))))

def Fit (D : Layout L) (W : Width) : Prop :=
  ∀ i, ChartMovie.widthOK L (W i) ∧
    Sizes (rad L i) (W i) (D.join i) (D.stop i + shift L i) (D.rim i)

structure Ready (D : Data F u L) (W : Width) : Prop where
  fit : Fit D.toLayout W
  regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ i q, q ∈ Icc (L/20) (D.stop i) →
    ∀ v, ‖v‖ ≤ 2*W i → OnAxis D i t q v
  route : ∀ t : Time, ∀ {A : Type} (p : A → Core L D.stop × P), Injective p →
    (∀ a, ‖(p a).2‖ ≤ 2*W (p a).1.val.1) →
    Routing.Compatible (F t.val) (solidAt D.tube t ∘ p)

theorem Layout.fit_eventually (D : Layout L) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ i : J, 0 < η → ChartMovie.widthOK L η ∧
      Sizes (rad L i) η (D.join i) (D.stop i + shift L i) (D.rim i) := by
  apply eventually_all.mpr
  intro i
  have h1 : 0 < L/1000000 := by linarith [D.positive]
  have h2 : 0 < D.stop i + shift L i - (3*rad L i + D.join i) := sub_pos.mpr (D.room i)
  have h3 : 0 < (D.rim i - D.join i)/2 := by linarith [D.upper i]
  filter_upwards [gt_mem_nhds h1,gt_mem_nhds h2,gt_mem_nhds h3] with η he hf hg hp
  refine ⟨⟨hp,he.le⟩,rad_pos D.positive i,hp,?_,D.lower i,?_,?_⟩
  · unfold rad
    split <;> linarith [D.positive]
  · linarith
  · linarith

theorem Layout.fit_width (D : Layout L) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : Width, (∀ i, W i ∈ Ioo (0:ℝ) r) → Fit D W := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp D.fit_eventually
  refine ⟨r,hr,fun W hW i => hf ?_ i (hW i).1⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (hW i).1]
  exact (hW i).2

variable (D : Data F u L)

theorem solid_derivative (i : J) : Continuous (fun z : ℝ × Section =>
    fderiv ℝ (D.tube i z.1) z.2) := by
  let j := ContinuousLinearMap.inr ℝ ℝ Section
  have h (z : ℝ × Section) :
      fderiv ℝ (D.tube i z.1) z.2 = (fderiv ℝ (uncurry (D.tube i)) z).comp j := by
    have hj : HasFDerivAt (fun v => (z.1,v)) j z.2 :=
      (hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact ((((D.smooth i).differentiable (by simp) z).hasFDerivAt).comp z.2 hj).fderiv
  simp_rw [h]
  exact ((D.smooth i).continuous_fderiv (by simp)).clm_comp continuous_const

theorem axis_open (hu : IsOpen u) (i : J) :
    IsOpen {z : P × ℝ × ℝ | OnAxis D i z.2.1 z.2.2 z.1} := by
  let φ := fun z : P × ℝ × ℝ => (z.2.1,z.2.2,z.1)
  have hφ : Continuous φ :=
    continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)
  have hB := (D.smooth i).continuous.comp hφ
  have hR := D.read_cont.comp (continuous_snd.fst.prodMk hB)
  have hN := ChartMovie.Pasting.ns_cont.comp hR
  exact (ContinuousLinearMap.isOpen_injective.preimage ((solid_derivative D i).comp hφ)).inter
    ((hu.preimage hB).inter ((isOpen_lt continuous_snd.snd continuous_const).union
      (isOpen_lt continuous_const hN)))

theorem axis_zero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : J) (q : ℝ)
    (hq : q ∈ Icc (L/20) (D.stop i)) : OnAxis D i t q 0 :=
  ⟨D.rank t ht i q hq,D.inside t ht i q hq,
    (lt_or_ge q (L/10)).imp_right (fun h => D.end_clear t ht i q ⟨h,hq.2⟩)⟩

theorem axis_width (hu : IsOpen u) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : P, ‖v‖ < r → ∀ i t, t ∈ Icc (0:ℝ) 1 →
      ∀ q ∈ Icc (L/20) (D.stop i), OnAxis D i t q v := by
  have hh : ∀ᶠ v in 𝓝 (0:P), ∀ i, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ q ∈ Icc (L/20) (D.stop i), OnAxis D i t q v := by
    apply eventually_all.mpr
    intro i
    let K := Icc (0:ℝ) 1 ×ˢ Icc (L/20) (D.stop i)
    have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have h : ∀ᶠ v in 𝓝 (0:P), ∀ z ∈ K, OnAxis D i z.1 z.2 v := by
      apply hc.eventually_forall_of_forall_eventually
      intro z hz
      exact (axis_open D hu i).mem_nhds (axis_zero D z.1 hz.1 i z.2 hz.2)
    exact h.mono (fun _ hv t ht q hq => hv (t,q) ⟨ht,hq⟩)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  exact ⟨r,hr,fun _ hv => h (by rwa [dist_zero_right])⟩

/-- All three separately obtained margins go into this threshold. -/
theorem uniform (hf : Regular F) (hu : IsOpen u) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : Width, (∀ i, W i ∈ Ioo (0:ℝ) r) → Ready D W := by
  obtain ⟨a,ha,h₁⟩ := D.toLayout.fit_width
  obtain ⟨b,hb,h₂⟩ := axis_width D hu
  obtain ⟨c,hc,h₃⟩ := routing_width D hf
  refine ⟨min a (min (b/2) (c/2)), by positivity, fun W hW => ?_⟩
  have h (i : J) := lt_min_iff.mp (hW i).2
  have he (i : J) := lt_min_iff.mp (h i).2
  refine ⟨h₁ W (fun i => ⟨(hW i).1,(h i).1⟩),?_,?_⟩
  · intro t ht i q hq v hv
    exact h₂ v (by linarith [(he i).1]) i t ht q hq
  · intro t A p hi hp
    exact h₃ t p hi (fun a => by linarith [hp a,(he (p a).1.val.1).2])

end SphereQ.Tubes
end
