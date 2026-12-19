import TestOrientation

/-!
# Covered charts for the two tests

The ordered charts are constructed on the actual sources. Label 3 in
chart order is the chosen eligible bubble. Its signed normal in the
simultaneous normal form agrees with the chosen coorientation, and the
three remaining signs refer to the geometric exterior octant.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing
open scoped ContDiff

variable {n : ℕ} {g : Fin n → Fin 5} {b : Fin n → Bool} {l : Fin 4 → Fin n}
  {X : Pt} {γ : ℝ → Param} {r : ℝ} {s : Bool} {k : Fin 4}

def reorder (k : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 3 k

theorem reorder_last (k : Fin 4) : reorder k 3 = k := by simp [reorder]

def eventOrder (l : Fin 4 → Fin n) (k : Fin 4) := l ∘ reorder k

def faceSigns (b : Fin n → Bool) (l : Fin 4 → Fin n) (k : Fin 4) :=
  orientation ∘ b ∘ eventOrder l k

def eventLevels (g : Fin n → Fin 5) (b : Fin n → Bool) (l : Fin 4 → Fin n)
    (k : Fin 4) (γ : ℝ → Param) (X : Pt) :=
  levels γ 0 X (z ∘ g ∘ eventOrder l k) (faceSigns b l k)

/-- Label 3 stays the bubble under the final orientation correction. -/
structure AuxiliaryChart (g : Fin n → Fin 5) (b : Fin n → Bool) (l : Fin 4 → Fin n)
    (k : Fin 4) (γ : ℝ → Param) (X : Pt) where
  χ : World → Pt
  ψ : World → Pt
  a : Fin 3 → ℝ
  p : Equiv.Perm (Fin 3)
  q : Equiv.Perm (Fin 4)
  order : Relabel p q
  ambient : Ambient χ ψ
  positive : Positive χ
  normal : NormalForm (fun w => eventLevels g b l k γ X w ∘ q)
    χ (retainedSigns (faceSigns b l k) ∘ p) a (orientation (b (l k)))
  coverage : ∀ᶠ L in 𝓝[>] (0 : ℝ), Covered (straighten (packet g b γ X) χ L)
    (component (eventOrder l k) ∘ q) a L

theorem auxiliary_chart (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t))
    (ha : affineAt γ 0 (-velocity s))
    (hI : StrictMono (z ∘ g ∘ l)) (hX : quadruple (z ∘ g ∘ l) (γ 0) X)
    (hr : ∀ t, TripleChart (z ∘ g ∘ l) k (γ t)) (hk : eligible s k)
    (ho : onlyLabels g (eventOrder l k) γ X) (hu : UniqueEvent (packet g b γ X)) :
    Nonempty (AuxiliaryChart g b l k γ X) := by
  have hsgn : ∀ j, IsSign (faceSigns b l k j) := fun _ => orientation_sign _
  have hε := retainedSigns_ok hsgn
  have hl : Function.Injective l := hI.injective.of_comp.of_comp
  have hm : Function.Injective (g ∘ eventOrder l k) :=
    hI.injective.of_comp.comp (reorder k).injective
  have hg : Transverse (eventLevels g b l k γ X) :=
    ready_transverse hc ha (neg_ne_zero.mpr (velocity_ne s)) (hp 0) hm
      (fun j => (hsgn j).ne) (fun j => hX (reorder k j))
  obtain ⟨H,χ,ψ,_,_,hN,hamb⟩ := ambient_normal_form hg hε
  have hs : side H 3 = orientation (b (l k)) := by
    have he := bubble_sign (o := faceSigns b l k) hc ha hI hX hr (reorder_last k) hk hsgn hε hN
    simpa only [faceSigns,eventOrder,Function.comp_apply,reorder_last] using he
  obtain ⟨p,q,χ',ψ',hq,hN',ha',hpos⟩ := choose_orientation hN hamb
  rw [hs] at hN'
  have hcont := packet_continuous hc (fun t => (hp t).positive) g b X
  have hU := component_patches (hl.comp (reorder k).injective)
  have hloc := packet_fibres (fun t => (hp t).positive) ho b
  have hfib : ∀ᶠ w in 𝓝 0, Fibres (packet g b γ X) (component (eventOrder l k) ∘ q) w
      (fun i => eventLevels g b l k γ X w (q i) = 0) :=
    hloc.mono fun _ hw => hw.relabel q
  have hε' : ChartMovie.signOK (retainedSigns (faceSigns b l k) ∘ p) := fun j => hε (p j)
  have hcov := uniform_coverage hcont hu ha' hε' hN' (hU.relabel q) hfib
  exact ⟨⟨χ',ψ',_,p,q,hq,ha',hpos,hN',hcov⟩⟩

theorem Scale.four_chart (h : Scale r) (s : Bool) (b : Fin 4 → Bool) (hk : eligible s k) :
    Nonempty (AuxiliaryChart firstFour b id k (priorFour r s) 0) := by
  have hp : ∀ t, Ready (priorFour r s t) := fun _ => h.four_ready _
  refine auxiliary_chart (priorFour_smooth r s) hp (h.priorFour_affine s)
    (labels_strict 4) ?_ (fun t => (hp t).chart 4 k) hk
      (priorFour_only r s (reorder k)) (h.priorFour_unique s b)
  rw [h.priorFour_zero]
  intro j
  simp [residual,sq]

theorem Scale.five_chart (h : Scale r) (s : Bool) (i : Fin 5) (b : Fin 5 → Bool)
    (hk : eligible s k) :
    Nonempty (AuxiliaryChart id b i.succAbove k (priorFive r s i) (crossingPt r s i)) := by
  have hp : ∀ t, Ready (priorFive r s i t) := fun _ => h.loop_ready _
  refine auxiliary_chart (priorFive_smooth r s i) hp (h.priorFive_affine s i)
    (labels_strict i) ?_ (fun t => (hp t).chart i k) hk
      (h.priorFive_only s i (reorder k)) (h.priorFive_unique s i b)
  rw [h.priorFive_zero]
  exact (crossing_quadruple r s i _).mpr rfl

namespace AuxiliaryChart
open MarkedDisks ChartMovie.Pasting
variable (M : AuxiliaryChart g b l k γ X)

def movie (L : ℝ) := straighten (packet g b γ X) M.χ L
def coding (L : ℝ) := codes (M.movie L) (component (eventOrder l k) ∘ M.q) M.a L

theorem signing : ChartMovie.signOK M.a := M.normal.signs

theorem chart :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), Chart (M.movie L) (M.coding L) M.a L ∧
      ∀ t x, normSq (M.movie L t x) ≤ (21*L)^2 →
        ∃ i, ∀ᶠ z in 𝓝 (t,x), ∃ p : Plane, M.coding L z.1 z.2 = some (code i p) :=
  M.coverage.mono fun _ h => ⟨h.chart,h.local_labels⟩

/-- Actual substitution on the full disjoint source in this chart:
no fourfold points anywhere, agreement on the incoming slice and the
specified twelve triples in the outgoing ball. -/
theorem substitution :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ hL : 0 < L, ∀ η, ∀ hw : ChartMovie.widthOK L η,
      let G := substitute (M.movie L) (M.coding L) (ChartMovie.complete hL hw M.a)
      (∀ t X, NoFourAt (G t) X) ∧
      (∀ t ≤ -2, G t = M.movie L t) ∧
      ∀ t, 2 ≤ t →
        {X | normSq X ≤ (60*L)^2 ∧ MarkedRound.ThreeAt (G t) X} =
          ChartMovie.twelvePoints M.a L ∧
        (ChartMovie.twelvePoints M.a L).ncard = 12 := by
  filter_upwards [M.chart] with L h hL η hw
  exact ⟨(smooth_substitution h.1 hL hw M.signing).1,
    fun _ ht => pre_event h.1 (ChartMovie.local_comparison hL hw M.signing) ht,
    fun _ ht => chart_twelve h.1 hL hw M.signing ht⟩

end AuxiliaryChart
end TestSpheres
