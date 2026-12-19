import TestChart
import SphereCrossing

/-!
# Regular substitution on all components of an auxiliary source

Here the four-disk bypass is put into the actual test-sphere charts.
The restored maps are regular homotopies on every sphere, with no
quadruple even across different components. The maps are unchanged
outside the comparison support.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing ChartMovie.Pasting MarkedDisks
open scoped ContDiff Manifold

variable {n : ℕ} {g : Fin n → Fin 5} {b : Fin n → Bool} {l : Fin 4 → Fin n}
  {X : Pt} {γ : ℝ → Param} {k : Fin 4} {L η : ℝ}

abbrev FamilyMap (n : ℕ) := ℝ → Fin n × SphereQ.S → Pt

def sheet (f : FamilyMap n) (j : Fin n) : SphereQ.Movie := fun t x => f t (j,x)

/-- This local calculation works for any source. A fixed label supplies
an injective affine parametrization of the old sheet. Its linear left
inverse recovers the smooth code, and the old spatial rank supplies the
rank of the recovered coordinates. -/
theorem smooth_at_label {S : Type*} [TopologicalSpace S]
    {f : ℝ → S → Pt} {c : ℝ → S → Option ChartMovie.Planes} {a : Fin 3 → ℝ}
    {φ : Plane → S} {p : Plane} {t : ℝ}
    (hc : Chart f c a L) (hr : RegularAt f φ (t,p)) (hp : ContinuousAt φ p)
    (hl : ∃ i, ∀ᶠ z in 𝓝 (t,φ p), ∃ u, c z.1 z.2 = some (code i u)) :
    SmoothCodeAt c φ (t,p) := by
  obtain ⟨i,hi⟩ := hl
  obtain ⟨A,v,ha,hv,he⟩ := SphereQ.plane_form a L i
  obtain ⟨B',hB'⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let B := B'.toContinuousLinearMap
  have hB (q : Plane) : B (A q) = q := DFunLike.congr_fun hB' q
  let m := fun s y => B (f s (φ y) - v s)
  have ht : Tendsto (fun z : ℝ × Plane => (z.1,φ z.2)) (𝓝 (t,p)) (𝓝 (t,φ p)) :=
    (continuousAt_fst.prodMk (hp.comp (f := Prod.snd) continuousAt_snd)).tendsto
  have hw : ∀ᶠ z in 𝓝 (t,p),
      c z.1 (φ z.2) = some (code i (m z.1 z.2)) ∧
      f z.1 (φ z.2) = v z.1 + A (m z.1 z.2) := by
    filter_upwards [ht.eventually hi] with z hz
    obtain ⟨q,hq⟩ := hz
    have hm : f z.1 (φ z.2) = v z.1 + A q :=
      ((hc.iso _).original _ _ hq).trans (he _ _)
    have eq : m z.1 z.2 = q := by unfold m; rw [hm,add_sub_cancel_left,hB]
    rw [eq]
    exact ⟨hq,hm⟩
  have hsm : ContDiffAt ℝ ∞ (Function.uncurry m) (t,p) :=
    B.contDiff.contDiffAt.comp (t,p) (f := fun z => f z.1 (φ z.2) - v z.1)
      (hr.1.sub (hv.contDiffAt.comp _ contDiffAt_fst))
  refine ⟨i,m,hsm,?_,hw.mono fun _ h => h.1⟩
  have ht' : Tendsto (fun q => (t,q)) (𝓝 p) (𝓝 (t,p)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have eq : f t ∘ φ =ᶠ[𝓝 p] (fun y => v t + A (m t y)) :=
    (ht'.eventually hw).mono fun _ h => h.2
  have hin : Function.Injective (fderiv ℝ (f t ∘ φ) p) := hr.2
  have hd : ContDiffAt ℝ ∞ (m t) p :=
    hsm.comp _ (f := fun q => (t,q)) (contDiffAt_const.prodMk contDiffAt_id)
  have hm := (A.hasFDerivAt.comp p (hd.differentiableAt (by simp)).hasFDerivAt).const_add (v t)
  rw [eq.fderiv_eq] at hin
  change Function.Injective (fderiv ℝ (fun y => v t + (⇑A ∘ m t) y) p) at hin
  rw [hm.fderiv] at hin
  exact fun _ _ e => hin (congrArg A e)

theorem substitute_sheet {f : FamilyMap n}
    {c : ℝ → Fin n × SphereQ.S → Option ChartMovie.Planes} {a : Fin 3 → ℝ}
    (hc : Chart f c a L)
    (hl : ∀ t x, normSq (f t x) ≤ (21*L)^2 →
      ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ u, c z.1 z.2 = some (code i u))
    (hL : 0 < L) (hw : ChartMovie.widthOK L η) (ha : ChartMovie.signOK a)
    {j : Fin n} (hr : SphereQ.Regular (sheet f j)) :
    SphereQ.Regular (sheet (substitute f c (ChartMovie.complete hL hw a)) j) := by
  apply SphereQ.regular_of_charts
  intro t x
  let φ := fun y => (j,SphereQ.param x y)
  have hp : ContinuousAt φ (SphereQ.ctr x) :=
    continuousAt_const.prodMk (SphereQ.param_smooth x).continuous.continuousAt
  have hold : RegularAt f φ (t,SphereQ.ctr x) := hr.chart t x
  exact regular_at hc (ChartMovie.local_comparison hL hw ha) hold
    (fun hs => smooth_at_label hc hold hp (hl _ _ hs))

namespace AuxiliaryChart
variable (M : AuxiliaryChart g b l k γ X)

def restore (L : ℝ) (F : FamilyMap n) : FamilyMap n :=
  fun t x => X + M.ψ (ChartMovie.Crossing.eventTime L t,F t x)

def bypass (hL : 0 < L) (hw : ChartMovie.widthOK L η) : FamilyMap n :=
  M.restore L (substitute (M.movie L) (M.coding L) (ChartMovie.complete hL hw M.a))

theorem sheet_regular (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, TestSpheres.positive (γ t))
    (j : Fin n) (L : ℝ) : SphereQ.Regular (sheet (M.movie L) j) := by
  have hr := round_regular hc (fun t => hp t (g j)) (b j)
  have hs : SphereQ.Regular (sheet (packet g b γ X) j) := by
    apply hr.post (v := fun _ y => y - X) (contDiff_snd.sub contDiff_const)
    intro t x
    change Function.Injective (fderiv ℝ (fun y => id y - X) x)
    rw [((hasFDerivAt_id (𝕜 := ℝ) x).sub_const X).fderiv]
    exact Function.injective_id
  exact hs.straight M.ambient L

theorem restore_regular {F : FamilyMap n} {j : Fin n}
    (h : SphereQ.Regular (sheet F j)) (L : ℝ) : SphereQ.Regular (sheet (M.restore L F) j) := by
  have hs := SphereQ.ambient_family h M.ambient.symm (time_smooth L)
  apply hs.post (v := fun _ y => X + y) (contDiff_const.add contDiff_snd)
  intro t x
  change Function.Injective (fderiv ℝ (fun y => X + id y) x)
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).const_add X).fderiv]
  exact Function.injective_id

theorem restore_no_four {F : FamilyMap n} {t : ℝ}
    (h : ∀ Y, NoFourAt (F t) Y) (L : ℝ) : ∀ Y, NoFourAt (M.restore L F t) Y := by
  intro Y a ha he
  apply h (F t (a 0)) a ha
  intro i
  exact (M.ambient.symm.bijective (ChartMovie.Crossing.eventTime L t)).1
    (add_left_cancel ((he i).trans (he 0).symm))

theorem restore_original (L t : ℝ) (x : Fin n × SphereQ.S) :
    M.restore L (M.movie L) t x =
      roundMap (γ (ChartMovie.Crossing.eventTime L t)) (g x.1) (b x.1) x.2 := by
  unfold restore movie straighten packet
  rw [M.ambient.left,add_sub_cancel]

theorem bypass_properties (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, TestSpheres.positive (γ t)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ hL : 0 < L, ∀ η, ∀ hw : ChartMovie.widthOK L η,
      (∀ j, SphereQ.Regular (sheet (M.bypass hL hw) j)) ∧
      (∀ t Y, NoFourAt (M.bypass hL hw t) Y) ∧
      ∀ t x, t ≤ -2 ∨ (21*L)^2 < normSq (M.movie L t x) →
        M.bypass hL hw t x =
          roundMap (γ (ChartMovie.Crossing.eventTime L t)) (g x.1) (b x.1) x.2 := by
  filter_upwards [M.chart] with L h hL η hw
  have hlocal := ChartMovie.local_comparison hL hw M.signing
  refine ⟨fun j => M.restore_regular (substitute_sheet h.1 h.2 hL hw M.signing
    (M.sheet_regular hc hp j L)) L,fun t => M.restore_no_four
      ((smooth_substitution h.1 hL hw M.signing).1 t) L,?_⟩
  intro t x hx
  have he : substitute (M.movie L) (M.coding L) (ChartMovie.complete hL hw M.a) t x =
      M.movie L t x := hx.elim (fun ht => congrFun (pre_event h.1 hlocal ht) x)
        (fixed_at h.1 hlocal x)
  rw [← M.restore_original L t x,bypass,restore,restore,he]

def terminal (L η : ℝ) (x : Fin n × SphereQ.S) :=
  X + M.ψ (SphereQ.window L,
    paste (M.movie L 2) id (M.coding L 2) (ChartMovie.target M.a L η) x)

theorem bypass_terminal (hL : 0 < L) (hw : ChartMovie.widthOK L η) :
    M.bypass hL hw 2 = M.terminal L η := by
  funext x
  unfold bypass restore substitute terminal
  rw [SphereQ.right_clock,ChartMovie.end_map M.signing hL hw le_rfl]

/-- Existence of an actual regular movie and endpoints for each
sufficiently small chart length. -/
def Replaced (L : ℝ) : Prop :=
  ∃ hL : 0 < L, ∃ η, ∃ hw : ChartMovie.widthOK L η,
    (∀ j, SphereQ.Regular (sheet (M.bypass hL hw) j)) ∧
    (∀ t Y, NoFourAt (M.bypass hL hw t) Y) ∧
    (∀ x, M.bypass hL hw (-2) x =
      roundMap (γ (-SphereQ.window L)) (g x.1) (b x.1) x.2) ∧
    M.bypass hL hw 2 = M.terminal L η ∧
    (∀ t x, (21*L)^2 < normSq (M.movie L t x) →
      M.bypass hL hw t x =
        roundMap (γ (ChartMovie.Crossing.eventTime L t)) (g x.1) (b x.1) x.2)

theorem replaced (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, TestSpheres.positive (γ t)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), M.Replaced L := by
  filter_upwards [self_mem_nhdsWithin,M.bypass_properties hc hp] with L hL h
  change 0 < L at hL
  have hw : ChartMovie.widthOK L (L/1000000) := ⟨by positivity,le_rfl⟩
  obtain ⟨hr,hq,he⟩ := h hL _ hw
  refine ⟨hL,_,hw,hr,hq,fun x => ?_,M.bypass_terminal hL hw,
    fun t x hx => he t x (.inr hx)⟩
  rw [he _ x (.inl le_rfl),SphereQ.left_clock]

end AuxiliaryChart

theorem Scale.four_replacement {r : ℝ} (h : Scale r) (s : Bool)
    (b : Fin 4 → Bool) (hk : eligible s k) :
    ∃ M : AuxiliaryChart firstFour b id k (priorFour r s) 0,
      ∀ᶠ L in 𝓝[>] (0 : ℝ), M.Replaced L := by
  obtain ⟨M⟩ := h.four_chart s b hk
  exact ⟨M,M.replaced (priorFour_smooth r s) (fun _ => (h.four_ready _).positive)⟩

theorem Scale.five_replacement {r : ℝ} (h : Scale r) (s : Bool) (i : Fin 5)
    (b : Fin 5 → Bool) (hk : eligible s k) :
    ∃ M : AuxiliaryChart id b i.succAbove k (priorFive r s i) (crossingPt r s i),
      ∀ᶠ L in 𝓝[>] (0 : ℝ), M.Replaced L := by
  obtain ⟨M⟩ := h.five_chart s i b hk
  exact ⟨M,M.replaced (priorFive_smooth r s i) (fun _ => (h.loop_ready _).positive)⟩

end TestSpheres
