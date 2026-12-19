import EventCoding
import EventOrientation

/-!
# The simultaneous event chart and the hypotheses of Seams

Starting with the derivatives of four source parametrizations, this file
constructs the common spatial chart, proves the coorientation conventions,
and supplies ChartMovie.Pasting.Chart and locally constant labels. Only
the original time is tested for a second quadruple value.
-/

noncomputable section
open Set Filter MarkedDisks ChartMovie.Pasting
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie.Crossing

variable {S : Type*} {f : ℝ → S → Pt} {φ : Fin 4 → Plane → S}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {U : Fin 4 → Set S}

theorem Fibres.relabel {w : World} {P : Fin 4 → Prop} (h : Fibres f U w P)
    (q : Equiv.Perm (Fin 4)) : Fibres f (U ∘ q) w (P ∘ q) := by
  refine ⟨?_,fun i => h.2 (q i)⟩
  intro x hx
  obtain ⟨i,hi⟩ := h.1 x hx
  exact ⟨q.symm i,by simpa only [Function.comp_apply,Equiv.apply_symm_apply]⟩

variable [TopologicalSpace S]

theorem Patches.relabel (h : Patches U) (q : Equiv.Perm (Fin 4)) : Patches (U ∘ q) :=
  ⟨fun i => h.open_sets (q i),fun i j hne => h.disjoint (q i) (q j) (q.injective.ne hne)⟩

/-- All coordinates and labels in the normal form refer to the same event.
The defining functions are ordered by the supplied parametrizations.
The chart labels may have the last two retained sheets interchanged. -/
structure Model (f : ℝ → S → Pt) (φ : Fin 4 → Plane → S) (A : World →L[ℝ] Levels)
    (ε : Fin 3 → ℝ) where
  G : World → Levels
  H : Levels → World
  χ : World → Pt
  ψ : World → Pt
  U : Fin 4 → Set S
  p : Equiv.Perm (Fin 3)
  q : Equiv.Perm (Fin 4)
  transverse : Transverse G
  derivative : fderiv ℝ G 0 = A
  defining : ∀ i, Defining (onPatch f (φ i)) (fun w => G w i)
  inverse : Inverse0 G H
  nonzero : ∀ i, coefficient (physicalTime H) i ≠ 0
  order : Relabel p q
  octant : signOK ε
  normal : NormalForm (fun w => G w ∘ q) χ (ε ∘ p) (signs H ε ∘ p) (side H 3)
  ambient : Ambient χ ψ
  positive : Positive χ
  patches : Patches U
  centre : ∀ i, φ (q i) 0 ∈ U i
  local_fibres : ∀ᶠ w in 𝓝 0, Fibres f U w (fun i => G w (q i) = 0)
  covered : ∀ᶠ L in 𝓝[>] (0 : ℝ), Covered (straighten f χ L) U (signs H ε ∘ p) L

namespace Model
variable (M : Model f φ A ε)

def a := signs M.H ε ∘ M.p
def σ := side M.H 3
def movie := straighten f M.χ
def coding (L : ℝ) := codes (M.movie L) M.U M.a L

theorem signs_ok : signOK M.a := M.normal.signs

theorem fourth_sign : IsSign M.σ := M.normal.fourth

theorem fourth_later :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < M.σ * M.G (t,M.ψ (t,0)) 3 := by
  simpa only [Function.comp_apply,M.order.last,σ] using M.normal.later M.ambient

theorem equations :
    ∀ᶠ w in 𝓝 0,
      (∀ i : Fin 3, (axis i (M.χ w) = 0 ↔ M.G w (M.p i).castSucc = 0) ∧
        (0 < axis i (M.χ w) ↔ 0 < ε (M.p i) * M.G w (M.p i).castSucc)) ∧
      (⟪asVector (M.χ w), direction M.a⟫ = w.1 / Real.sqrt 3 ↔ M.G w 3 = 0) ∧
      SameSide (⟪asVector (M.χ w), fourthNormal M.a M.σ⟫ + M.σ * (w.1 / Real.sqrt 3))
        (M.G w 3) := by
  simpa only [Function.comp_apply,M.order.first,M.order.last,a,σ] using
    M.normal.unit_equations (fun i => M.octant (M.p i))

theorem chart :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), Chart (M.movie L) (M.coding L) M.a L ∧
      ∀ t x, normSq (M.movie L t x) ≤ (21*L)^2 →
        ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ p : Plane, M.coding L z.1 z.2 = some (code i p) :=
  M.covered.mono fun _ h => ⟨h.chart,h.local_labels⟩

end Model

variable [CompactSpace S] [T2Space S]

/-- A version with the time isolation already supplied, as in a generic
homotopy. No smoothness outside the four local patches is needed here. -/
theorem SourceEvent.model_of_unique (h : SourceEvent f φ A) (hu : UniqueEvent f)
    (hε : signOK ε) : Nonempty (Model f φ A ε) := by
  obtain ⟨G,U,hG,hD,hg,hU,hx,hfib⟩ := h.define_and_isolate
  obtain ⟨H,χ,ψ,hInv,hn,hN,ha⟩ := ambient_normal_form hG hε
  obtain ⟨p,q,χ',ψ',hord,hN',ha',hpos⟩ := choose_orientation hN ha
  have hfib' : ∀ᶠ w in 𝓝 0, Fibres f (U ∘ q) w (fun i => G w (q i) = 0) :=
    hfib.mono fun _ hw => hw.relabel q
  have hε' : signOK (ε ∘ p) := fun i => hε (p i)
  have hc := uniform_coverage h.continuous hu ha' hε' hN' (hU.relabel q) hfib'
  exact ⟨⟨G,H,χ',ψ',U ∘ q,p,q,hG,hD,hg,hInv,hn,hord,hε,hN',ha',hpos,
    hU.relabel q,fun i => hx (q i),hfib',hc⟩⟩

/-- Compact-source simultaneous normal form, including the global
orientation-preserving diffeomorphisms and exact local chart coverage. -/
theorem SourceEvent.model (h : SourceEvent f φ A) (hr : RegularAtZero f)
    (h0 : ∀ X, X ≠ 0 → NoFourAt (f 0) X) (hε : signOK ε) :
    Nonempty (Model f φ A ε) :=
  h.model_of_unique (h.unique hr h0) hε

/-- Direct interface to ChartMovie.Pasting and the smooth-label argument
for a compact parametrized immersion. -/
theorem SourceEvent.comparison_chart (h : SourceEvent f φ A) (hr : RegularAtZero f)
    (h0 : ∀ X, X ≠ 0 → NoFourAt (f 0) X) (hε : signOK ε) :
    ∃ (χ ψ : World → Pt) (a : Fin 3 → ℝ),
      Ambient χ ψ ∧ Positive χ ∧ χ 0 = 0 ∧ signOK a ∧
      ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ c : ℝ → S → Option Planes,
        Chart (straighten f χ L) c a L ∧
        ∀ t x, normSq (straighten f χ L t x) ≤ (21*L)^2 →
          ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ p : Plane, c z.1 z.2 = some (code i p) := by
  obtain ⟨M⟩ := h.model hr h0 hε
  exact ⟨M.χ,M.ψ,M.a,M.ambient,M.positive,M.normal.zero,M.signs_ok,
    M.chart.mono fun L hl => ⟨M.coding L,hl⟩⟩

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.SourceEvent.model
#print axioms ChartMovie.Crossing.Model.equations
#print axioms ChartMovie.Crossing.SourceEvent.comparison_chart
