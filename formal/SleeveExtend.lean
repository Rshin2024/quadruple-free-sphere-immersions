import SleeveRank

/-!
# Smooth extensions from a compact parameter interval

These lemmas keep all defining functions genuinely smooth on the whole
parameter line. Inversions and normalizations are used only where the
corresponding nonvanishing conditions hold.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extend_interval {f : ℝ → E} {U : Set ℝ} (ho : IsOpen U) (hc : I ⊆ U)
    (hs : ∀ s ∈ U, ContDiffAt ℝ ∞ f s) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ ∀ s ∈ I, g s = f s := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), ∀ s ∈ I, d+s ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s h₁
    exact ((continuous_fst.add continuous_snd).continuousAt (x:=((0:ℝ),s))).eventually
      (ho.mem_nhds (by change 0+s ∈ U; rw [zero_add]; exact hc h₁))
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  let β : ContDiffBump ((1:ℝ)/2) := ⟨1/2,1/2+ε/2,by norm_num,by linarith⟩
  have hU (s : ℝ) (h : dist s (1/2) ≤ β.rOut) : s ∈ U := by
    rw [Real.dist_eq,abs_le] at h
    change -(1/2+ε/2) ≤ s-1/2 ∧ s-1/2 ≤ 1/2+ε/2 at h
    rcases le_total s 0 with hl|hl
    · simpa using hb (y:=s) (by rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [h.1])
        0 zero_mem
    rcases le_total s 1 with hr|hr
    · exact hc ⟨hl,hr⟩
    simpa using hb (y:=s-1)
      (by rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [h.2]) 1 one_mem
  refine ⟨fun s => β s • f s, contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro s
    rcases le_or_gt (dist s (1/2)) β.rOut with h|h
    · exact β.contDiffAt.smul (hs s (hU _ h))
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [(continuous_id.dist (continuous_const (y:=((1:ℝ)/2)))).continuousAt.eventually
      (lt_mem_nhds h)] with x hx
    rw [β.zero_of_le_dist (x:=x) hx.le,zero_smul]
  · intro s h
    dsimp only
    rw [β.one_of_mem_closedBall,one_smul]
    rw [mem_closedBall,Real.dist_eq,abs_le]
    change -(1/2:ℝ) ≤ s-1/2 ∧ s-1/2 ≤ 1/2
    constructor <;> linarith [h.1,h.2]

theorem smooth_inverse {F : ℝ → Full} (hF : ContDiff ℝ ∞ F)
    (hi : ∀ t ∈ I, Injective (F t)) :
    ∃ R : ℝ → Y →L[ℝ] Section, ContDiff ℝ ∞ R ∧
      ∀ t ∈ I, LeftInverse (R t) (F t) ∧ RightInverse (R t) (F t) := by
  let U := {t : ℝ | Injective (F t)}
  have ho : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage hF.continuous
  have hs (t : ℝ) (ht : t ∈ U) :
      ContDiffAt ℝ ∞ (fun t => (F t).inverse) t :=
    (full_invertible (show Injective (F t) from ht)).contDiffAt_map_inverse.comp t hF.contDiffAt
  obtain ⟨R,hR,hr⟩ := extend_interval ho (fun _ ht => hi _ ht) hs
  refine ⟨R,hR,fun t ht => ?_⟩
  rw [hr t ht]
  have h := full_invertible (hi t ht)
  have h₁ : LeftInverse (F t).inverse (F t) := fun x => h.inverse_apply_eq.mpr rfl
  exact ⟨h₁,h₁.rightInverse_of_surjective h.surjective⟩

theorem smooth_normalize {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (hn : ∀ t ∈ I, f t ≠ 0) :
    ∃ g : ℝ → V, ContDiff ℝ ∞ g ∧ ∀ t ∈ I, g t = Orthogonalize.normalize (f t) := by
  let U := {t : ℝ | f t ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  apply extend_interval ho (fun _ ht => hn _ ht)
  intro t ht
  exact ((hf.contDiffAt.norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul hf.contDiffAt

theorem safe_recip {ε : ℝ} (h : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ≥ ε, g x = x⁻¹ := by
  let h₀ := MarkedRound.step (ε/2) ε
  let f := fun x => (1-h₀ x)*ε + h₀ x*x
  have hs : ContDiff ℝ ∞ h₀ := MarkedRound.step_smooth _ _
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_id)
  have hp (x : ℝ) : 0 < f x := by
    rcases le_or_gt x (ε/2) with hx|hx
    · simpa [f,h₀,WallSwitch.step_zero (half_lt_self h) hx] using h
    exact Orthogonalize.mix_pos (MarkedRound.step_range _ _ _) h (by linarith)
  refine ⟨fun x => (f x)⁻¹,hf.inv (fun x => (hp x).ne'),?_⟩
  intro x hx
  simp [f,h₀,WallSwitch.step_one (half_lt_self h) hx]

end SphereQ.Sleeves
end
