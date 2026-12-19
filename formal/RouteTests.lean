import RouteAvoid

/-! # Relative incidence tests, including revisits to the same foot -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

structure Tests (F : Movie) (A : Curves) (m : Sites) (b : ℝ) : Prop where
  one : Separate 1 3 0 F A m b
  two : Separate 2 1 0 F A m b
  three : Separate 3 0 0 F A m b
  foot : Separate 0 2 1 F A m b
  mixed : Separate 1 0 1 F A m b
  both : Separate 0 0 2 F A m b
  fixed : PairClear A b

variable {F : Movie} {A : Curves} {m : Sites} {b t : ℝ}

theorem tests_ae (h : SmoothData F A m) (hb : b < 1) :
    ∀ᵐ B ∂volume, Tests (vary F B.1) (curve A m b B) m b := by
  have H (k r n : ℕ) (hk : k ≤ 5) (hn : r+n ≤ 5)
      (hd : 4+k+2*r < 3*(k+r+n)) := separate_ae h b hk hn hd
  filter_upwards [H 1 3 0 (by decide) (by decide) (by decide),
    H 2 1 0 (by decide) (by decide) (by decide),
    H 3 0 0 (by decide) (by decide) (by decide),
    H 0 2 1 (by decide) (by decide) (by decide),
    H 1 0 1 (by decide) (by decide) (by decide),
    H 0 0 2 (by decide) (by decide) (by decide),pair_ae h hb]
    with B h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

def nil {X : Type*} : Fin 0 → X := Fin.elim0

theorem sum_inj {X Y Z : Type*} {p : X → Z} {q : Y → Z}
    (hp : Injective p) (hq : Injective q) (h : ∀ i j, p i ≠ q j) :
    Injective (Sum.elim p q) := by
  rintro (i|i) (j|j) h'
  · exact congrArg Sum.inl (hp h')
  · exact (h i j h').elim
  · exact (h j i h'.symm).elim
  · exact congrArg Sum.inr (hq h')

theorem tiny_inj {X Y : Type*} [Subsingleton X] (p : X → Y) : Injective p :=
  fun _ _ _ => Subsingleton.elim _ _

variable {u v w : Arc} {x y z : S}

theorem Tests.interior_one (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : u.2 ∈ Ioo b 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : F t x = val A t u) (ey : F t y = val A t u) (ez : F t z = val A t u) :
    False := by
  refine h.one t ht ![u] (tiny_inj _) ?_ ![x,y,z] nil
    (sum_inj (triple_inj hxy hxz hyz) (tiny_inj _) (fun _ j => j.elim0))
    (val A t u) ?_ ?_ (fun j => j.elim0)
  · intro i; fin_cases i; exact hu
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; exact ex; exact ey; exact ez

theorem Tests.interior_two (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : u.2 ∈ Ioo b 1) (hv : v.2 ∈ Ioo b 1)
    (hn : u ≠ v) (e : val A t v = val A t u) (ex : F t x = val A t u) : False := by
  refine h.two t ht ![u,v] (pair_inj hn) ?_ ![x] nil
    (sum_inj (tiny_inj _) (tiny_inj _) (fun _ j => j.elim0))
    (val A t u) ?_ ?_ (fun j => j.elim0)
  · intro i; fin_cases i; exact hu; exact hv
  · intro i; fin_cases i; rfl; exact e
  · intro i; fin_cases i; exact ex

theorem Tests.interior_three (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : u.2 ∈ Ioo b 1) (hv : v.2 ∈ Ioo b 1) (hw : w.2 ∈ Ioo b 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (e : val A t v = val A t u) (f : val A t w = val A t u) : False := by
  refine h.three t ht ![u,v,w] (triple_inj huv huw hvw) ?_ nil nil
    (sum_inj (tiny_inj _) (tiny_inj _) (fun _ j => j.elim0))
    (val A t u) ?_ (fun j => j.elim0) (fun j => j.elim0)
  · intro i; fin_cases i; exact hu; exact hv; exact hw
  · intro i; fin_cases i; rfl; exact e; exact f

theorem Tests.at_foot (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (i : J) (hxy : x ≠ y) (hx : x ≠ m i t) (hy : y ≠ m i t)
    (ex : F t x = F t (m i t)) (ey : F t y = F t (m i t)) : False := by
  refine h.foot t ht nil (tiny_inj _) (fun j => j.elim0) ![x,y] ![i]
    (sum_inj (pair_inj hxy) (tiny_inj _) ?_) (F t (m i t)) (fun j => j.elim0) ?_ ?_
  · intro a c; fin_cases c; fin_cases a; exact hx; exact hy
  · intro a; fin_cases a; exact ex; exact ey
  · intro a; fin_cases a; rfl

theorem Tests.foot_one (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (i : J) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : F t x = F t (m i t)) (ey : F t y = F t (m i t))
    (ez : F t z = F t (m i t)) : False := by
  by_cases hx : x = m i t
  · subst x; exact h.at_foot ht i hyz hxy.symm hxz.symm ey ez
  by_cases hy : y = m i t
  · subst y; exact h.at_foot ht i hxz hx hyz.symm ex ez
  exact h.at_foot ht i hxy hx hy ex ey

theorem Tests.foot_mix (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (i : J) (hu : u.2 ∈ Ioo b 1) (he : val A t u = F t (m i t)) : False := by
  refine h.mixed t ht ![u] (tiny_inj _) ?_ nil ![i]
    (sum_inj (tiny_inj _) (tiny_inj _) (fun j _ => j.elim0))
    (F t (m i t)) ?_ (fun j => j.elim0) ?_
  · intro a; fin_cases a; exact hu
  · intro a; fin_cases a; exact he
  · intro a; fin_cases a; rfl

theorem Tests.foot_pair (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (i j : J) (hn : m i t ≠ m j t) (he : F t (m i t) = F t (m j t)) : False := by
  refine h.both t ht nil (tiny_inj _) (fun k => k.elim0) nil ![i,j]
    (sum_inj (tiny_inj _) ?_ (fun k _ => k.elim0))
    (F t (m j t)) (fun k => k.elim0) (fun k => k.elim0) ?_
  · intro a c; fin_cases a <;> fin_cases c <;> simp [hn,hn.symm]
  · intro a; fin_cases a; exact he; rfl

end SphereQ.Route
end
#print axioms SphereQ.Route.tests_ae
