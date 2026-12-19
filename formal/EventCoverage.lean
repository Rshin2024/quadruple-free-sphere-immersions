import EventPlanes
import EventCompact

/-!
# Uniform coverage on the closed ball of radius 60L

The estimates hold simultaneously for all reparametrized times, including
the constant tails. The compact-source fibre description is pulled back
through the smooth inverse spatial coordinates.
-/

noncomputable section
open Set Filter Metric MarkedDisks ChartMovie.Pasting
open scoped ContDiff Topology
namespace ChartMovie.Crossing

theorem norm_of_normSq {X : Pt} {r : ℝ} (hr : 0 ≤ r) (hx : normSq X ≤ r^2) :
    ‖X‖ ≤ r := by
  unfold normSq at hx
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  simp only [Real.norm_eq_abs]
  refine ⟨?_,?_,?_⟩ <;> apply (sq_le_sq₀ (abs_nonneg _) hr).mp <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg X.1, sq_nonneg X.2.1, sq_nonneg X.2.2]

/-- Any neighbourhood of the spacetime origin contains the required
closed cylinder for every sufficiently small positive scale. -/
theorem cylinder {P : World → Prop} (h : ∀ᶠ w in 𝓝 0, P w) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ t X, normSq X ≤ (60*L)^2 → P (eventTime L t,X) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  have hlt : ∀ᶠ L in 𝓝[>] (0 : ℝ), L < r/60 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < r/60))
  filter_upwards [self_mem_nhdsWithin,hlt] with L hL hl
  change 0 < L at hL
  intro t X hx
  apply hr'
  rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  have hs : Real.sqrt 3 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  constructor
  · exact (eventTime_bound hL t).trans_lt (by nlinarith)
  · exact (norm_of_normSq (by positivity : 0 ≤ 60*L) hx).trans_lt (by linarith)

variable {S : Type*} {f : ℝ → S → Pt} {χ ψ : World → Pt}
  {G : World → Levels} {U : Fin 4 → Set S} {ε a : Fin 3 → ℝ} {σ L t : ℝ}

def straighten (f : ℝ → S → Pt) (χ : World → Pt) (L t : ℝ) (x : S) : Pt :=
  χ (eventTime L t, f (eventTime L t) x)

theorem straighten_iff (h : Ambient χ ψ) (X : Pt) (x : S) :
    straighten f χ L t x = X ↔ f (eventTime L t) x = ψ (eventTime L t,X) := by
  constructor
  · intro he
    rw [← he]
    exact (h.left _ _).symm
  · intro he
    rw [straighten,he,h.right]

theorem straighten_fibres (h : Ambient χ ψ) (hε : signOK ε)
    (hn : NormalForm G χ ε a σ)
    {X : Pt} (hf : Fibres f U (eventTime L t,ψ (eventTime L t,X))
      (fun i => G (eventTime L t,ψ (eventTime L t,X)) i = 0))
    (heq : Equations G χ ε a σ (eventTime L t,ψ (eventTime L t,X))) :
    Fibres (straighten f χ L) U (t,X) (ModelPlane a L t X) := by
  have he (x : S) := straighten_iff (L := L) (t := t) (f := f) h X x
  refine ⟨fun x hx => hf.1 x ((he x).mp hx),?_⟩
  intro i
  have hp := model_iff hn.signs hε hn.fourth heq i
  rw [h.right] at hp
  have hb := hf.2 i
  constructor
  · apply (hp.trans hb.iff).trans
    exact exists_congr fun x => and_congr_right fun _ => (he x).symm
  · intro x hx y hy hx' hy'
    exact hb.unique x hx y hy ((he x).mp hx') ((he y).mp hy')

variable [TopologicalSpace S]

theorem straighten_continuous (hf : Continuous (Function.uncurry f))
    (hχ : ContDiff ℝ ∞ χ) (L : ℝ) : Continuous (Function.uncurry (straighten f χ L)) := by
  have ht : Continuous (fun z : ℝ × S => eventTime L z.1) :=
    (time_smooth L).continuous.comp continuous_fst
  exact hχ.continuous.comp (ht.prodMk (hf.comp (ht.prodMk continuous_snd)))

/-- These fields describe actual old preimages. They make no reference
to a choice of codes. -/
structure Covered (f : ℝ → S → Pt) (U : Fin 4 → Set S) (a : Fin 3 → ℝ) (L : ℝ) :
    Prop where
  positive : 0 < L
  signs : signOK a
  patches : Patches U
  continuous : Continuous (Function.uncurry f)
  fibres : ∀ t X, normSq X ≤ (60*L)^2 → Fibres f U (t,X) (ModelPlane a L t X)
  exterior : ∀ t X, X ≠ 0 → NoFourAt (f t) X

theorem uniform_coverage (hf : Continuous (Function.uncurry f))
    (hu : UniqueEvent f) (h : Ambient χ ψ) (hε : signOK ε)
    (hn : NormalForm G χ ε a σ) (hp : Patches U)
    (hlocal : ∀ᶠ w in 𝓝 0, Fibres f U w (fun i => G w i = 0)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), Covered (straighten f χ L) U a L := by
  have hz : liftSpace ψ 0 = 0 := by
    have he := h.left 0 0
    rw [Prod.mk_zero_zero,hn.zero] at he
    exact Prod.ext rfl he
  have ht : Tendsto (liftSpace ψ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (liftSpace ψ) := continuous_fst.prodMk h.inv_smooth.continuous
    simpa only [hz] using hc.tendsto 0
  have ht' : Tendsto (Prod.fst : World → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have hwin := (ht.eventually (hlocal.and hn.planes)).and (ht'.eventually hu)
  filter_upwards [self_mem_nhdsWithin,cylinder hwin] with L hL hcy
  refine ⟨hL,hn.signs,hp,straighten_continuous hf h.smooth L,?_,?_⟩
  · intro t X hx
    have hxy := (hcy t X hx).1
    exact straighten_fibres h hε hn hxy.1 hxy.2
  · intro t X hx p hi he
    have h₀ := (hcy t 0 (by simp [normSq]; positivity)).2
    have hbad : ¬NoFourAt (f (eventTime L t)) (ψ (eventTime L t,X)) :=
      fun hn' => hn' p hi fun i => (straighten_iff h X _).mp (he i)
    obtain ⟨ht₀,hx₀⟩ := h₀ _ hbad
    apply hx
    calc
      X = χ (eventTime L t,ψ (eventTime L t,X)) := (h.right _ _).symm
      _ = 0 := by rw [hx₀,ht₀,Prod.mk_zero_zero,hn.zero]

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.uniform_coverage
