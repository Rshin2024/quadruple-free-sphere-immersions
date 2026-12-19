import RouteCollars

/-! # Relative general position for a moving family of four axes

No genericity of the original background movie is assumed. To obtain
the required incidences, it and the free parts of the axes are varied
simultaneously. The source positions of the feet are left unchanged.
-/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

abbrev span := Icc (0:ℝ) 1
def boundary (t : ℝ) := t = 0 ∨ t = 1

theorem boundary_of (t : ℝ) (ht : t ∈ span) (h : t ∉ Ioo (0:ℝ) 1) : boundary t := by
  rcases ht.1.eq_or_lt with h0|h0
  · exact .inl h0.symm
  exact .inr (ht.2.eq_or_lt.resolve_right (fun h1 => h ⟨h0,h1⟩))

structure Seed (u : U) (F : Movie) (A : Curves) (m : Sites) (b : ℝ) (c : ℝ → Y)
    : Prop extends SmoothData F A m where
  allowed : Allowed u F
  open_set : IsOpen u
  positive : 0 < b
  short : b < 1
  center : ContDiff ℝ ∞ c
  start : ∀ i t, t ∈ span → A i t 0 = c t
  clear : Clear F A b
  different : ∀ t ∈ span, Injective (fun i => m i t)
  collars : ∀ t ∈ span, ∀ v w : Station, v.val.2 ≤ b → w.val.2 ≤ b →
    onArc A t v = onArc A t w → v = w
  first : ∀ i t, t ∈ span → ∀ q ∈ Icc 0 b, deriv (A i t) q ≠ 0
  last : ∀ i t, t ∈ span → deriv (A i t) 1 ≠ 0
  avoids : ∀ i t, t ∈ span → ∀ q ∈ Ioc 0 b, A i t q ≠ c t
  inside : ∀ i t, t ∈ span → ∀ q ∈ Icc 0 b, A i t q ∈ u
  compatible : ∀ t, boundary t → Compatible F A t
  moving : ∀ i t, boundary t → ∀ q ∈ span, deriv (A i t) q ≠ 0
  separate : ∀ i t, boundary t → ∀ q ∈ Ioc (0:ℝ) 1, A i t q ≠ c t
  placed : ∀ i t, boundary t → ∀ q ∈ span, A i t q ∈ u

structure Result (u : U) (F G : Movie) (A D : Curves) (m : Sites) (b : ℝ) (c : ℝ → Y)
    : Prop extends SmoothData G D m where
  allowed : Allowed u G
  clear : Clear G D b
  background_fixed : ∀ t ∉ Ioo (0:ℝ) 1, G t = F t
  axes_fixed : ∀ t ∉ Ioo (0:ℝ) 1, ∀ i, D i t = A i t
  initial : ∀ i t q, q ≤ b → D i t q = A i t q
  final : ∀ i t, deriv (D i t) 1 = deriv (A i t) 1
  compatible : ∀ t ∈ span, Compatible G D t
  moving : ∀ i t, t ∈ span → ∀ q ∈ span, deriv (D i t) q ≠ 0
  separate : ∀ i t, t ∈ span → ∀ q ∈ Ioc (0:ℝ) 1, D i t q ≠ c t
  placed : ∀ i t, t ∈ span → ∀ q ∈ span, D i t q ∈ u

variable {F : Movie} {A : Curves} {m : Sites} {b : ℝ} {u : U} {c : ℝ → Y}

/-- The extra predicate may impose any further open smallness requirements
including transversality of the prescribed foot velocity to the new sheet. -/
theorem route (s : Seed u F A m b c) (a : Y) (ha : ∀ y : Y, y ≠ a → y ∈ u)
    {P₀ : Param → Prop} (hP : ∀ᶠ B in 𝓝 0, P₀ B) :
    ∃ B : Param, P₀ B ∧ Result u F (vary F B.1) A (curve A m b B) m b c := by
  have h := s.toSmoothData
  obtain ⟨B,⟨hp,hg,hclear⟩,hh,hs,hc,ha'⟩ :=
    choose_near (hP.and ((vary_good s.allowed s.open_set).and (clear_near h s.clear)))
      ((tests_ae h s.short).and ((speed_ae h b).and ((away_ae h b s.center).and
        (away_ae h b (contDiff_const (c:=a))))))
  have H := clear_perturbed s.short hclear m
  have hb := s.short
  refine ⟨B,hp,h.perturb hb B,hg,H,fun _ ht => vary_off _ _ ht,
    fun _ ht i => times_fixed ht _ _ _ _ i,fun i t _ hq => starts_fixed hb hq _ _ _ i t,
    ends_deriv h hb B,?_,?_,?_,?_⟩
  · intro t ht
    by_cases ht' : t ∈ Ioo (0:ℝ) 1
    · apply hh.compatible ht'
      refine ⟨s.different t ht,fun i => ends_match h hb B i t,
        fun i _ hq x => H t ht i _ (Ioc_subset_Icc_self hq) x,?_⟩
      intro v w hv hw he
      unfold onArc val at he
      rw [starts_fixed hb hv,starts_fixed hb hw] at he
      exact s.collars t ht v w hv hw he
    exact time_compatible ht' B (s.compatible _ (boundary_of t ht ht'))
  · intro i t ht q hq
    by_cases ht' : t ∈ Ioo (0:ℝ) 1
    · rcases le_or_gt q b with hq'|hq'
      · rw [starts_deriv h hb hq']
        exact s.first i t ht _ ⟨hq.1,hq'⟩
      rcases hq.2.eq_or_lt with rfl|h1
      · rw [ends_deriv h hb]
        exact s.last i _ ht
      exact hs _ _ _ ht' ⟨hq',h1⟩
    rw [times_fixed ht']
    exact s.moving i t (boundary_of t ht ht') q hq
  · intro i t ht q hq
    by_cases ht' : t ∈ Ioo (0:ℝ) 1
    · rcases le_or_gt q b with hq'|hq'
      · rw [starts_fixed hb hq']
        exact s.avoids i t ht _ ⟨hq.1,hq'⟩
      rcases hq.2.eq_or_lt with rfl|h1
      · rw [ends_match h hb,← s.start i t ht,← starts_fixed hb s.positive.le A m B]
        exact H _ ht _ _ ⟨le_rfl,s.positive.le⟩ _
      exact hc _ _ _ ht' ⟨hq',h1⟩
    rw [times_fixed ht']
    exact s.separate i t (boundary_of t ht ht') q hq
  · intro i t ht q hq
    by_cases ht' : t ∈ Ioo (0:ℝ) 1
    · rcases le_or_gt q b with hq'|hq'
      · rw [starts_fixed hb hq']
        exact s.inside i t ht _ ⟨hq.1,hq'⟩
      rcases hq.2.eq_or_lt with rfl|h1
      · rw [ends_match h hb]
        exact (hg.good _).inside _
      exact ha _ (ha' _ _ _ ht' ⟨hq',h1⟩)
    rw [times_fixed ht']
    exact s.placed i t (boundary_of t ht ht') q hq

end SphereQ.Route
end
#print axioms SphereQ.Route.route
