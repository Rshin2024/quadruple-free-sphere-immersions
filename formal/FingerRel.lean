import FingerFilm

/-!
# Relative regular homotopies on a prescribed exterior

The set of fixed points is a set of source points. All equalities
here are equalities of the parametrized maps throughout the motion.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff
namespace SphereQ.Finger

def FixedJoin (u : U) (C : Set S) (f g : Map) : Prop :=
  ∃ F : Movie, Allowed u F ∧ F 0 = f ∧ F 1 = g ∧ ∀ t x, x ∈ C → F t x = f x

variable {u : U} {f g k : Map} {F G : Movie} {C : Set S} {a b : ℝ}

theorem FixedJoin.joined (h : FixedJoin u C f g) : Joined u f g := by
  obtain ⟨H,hH,h0,h1,_⟩ := h
  exact ⟨H,hH,h0,h1⟩

theorem FixedJoin.trans (h : FixedJoin u C f g) (h' : FixedJoin u C g k) :
    FixedJoin u C f k := by
  obtain ⟨H,hH,h0,h1,he⟩ := h
  obtain ⟨J,hJ,h₀,h₁,hz⟩ := h'
  refine ⟨joinMovie H J,hH.join hJ (h1.trans h₀.symm),?_,?_,?_⟩
  · simpa [joinMovie] using h0
  · norm_num [joinMovie];exact h₁
  intro t x hx
  unfold joinMovie
  split
  · exact he _ _ hx
  exact (hz _ _ hx).trans ((congrFun h1 x).symm.trans (he _ _ hx))

theorem FixedJoin.between (h : Allowed u F) (ha : F a = f) (hb : F b = g)
    (he : ∀ t x, x ∈ C → F t x = f x) : FixedJoin u C f g := by
  let φ : ℝ → ℝ := fun s => (1-s)*a+s*b
  have hs : ContDiff ℝ ∞ φ := ((contDiff_const.sub contDiff_id).mul contDiff_const).add
    (contDiff_id.mul contDiff_const)
  refine ⟨fun s => F (φ s),⟨h.smooth.retime hs,fun _ => h.good _⟩,
    by simpa [φ],by simpa [φ],fun _ => he _⟩

theorem FixedJoin.interval (h : SphereQ.Regular F) (hi : ∀ t x, F t x ∈ u)
    (hab : a ≤ b) (hh : ∀ s ∈ Icc a b, Free (F s))
    (he : ∀ t x, x ∈ C → F t x = F a x) : FixedJoin u C (F a) (F b) := by
  let φ := fun s => a + Real.smoothTransition s * (b-a)
  have hs : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hm (s) : φ s ∈ Icc a b := by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    unfold φ
    constructor <;> nlinarith
  exact ⟨fun s => F (φ s),⟨h.1.retime hs,fun s => ⟨h.2 _,hh _ (hm s),hi _⟩⟩,
    by simp [φ],by simp [φ],fun _ => he _⟩

end SphereQ.Finger
end
