import Certificate

/-!
# Pasting the comparison into an isolated event

Two consequences that can be checked without formalizing transversality
or constructing an event chart. First, a slice with an isolated four-sheet
chart acquires no quadruples under substitution. The background may have
its original quadruple in the chart. Secondly, the regularity conclusions
survive arbitrary smooth time-dependent spatial changes of coordinates on
both sides. The hypotheses needed to obtain those coordinates for an
immersion are separate from this calculation.
-/
noncomputable section
open Set Filter Metric MarkedDisks
open scoped ContDiff Topology
namespace ChartMovie
namespace Pasting
variable {L η t : ℝ} {a : Fin 3 → ℝ} {S Y : Type*}

def region (L : ℝ) (e : Pt → Y) := e '' {X | normSq X ≤ (21*L)^2}

def NoFourAt (f : S → Y) (y : Y) :=
  ∀ p : Fin 4 → S, Function.Injective p → ¬ ∀ i, f (p i) = y

/-- Points of the original source in the coordinate neighborhoods are
coded by a label and two plane coordinates. A point outside all four is
assigned none. This coding can depend on the time slice. -/
structure Isolated (f : S → Y) (e : Pt → Y) (c : S → Option Planes)
    (a : Fin 3 → ℝ) (L t : ℝ) : Prop where
  chart : Function.Injective e
  unique : ∀ x x' p, c x = some p → c x' = some p → x = x'
  original : ∀ x p, c x = some p → f x = e (baseline a L t p)
  separate : ∀ x, c x = none → f x ∉ region L e
  elsewhere : ∀ y, y ∉ region L e → NoFourAt f y

def paste (f : S → Y) (e : Pt → Y) (c : S → Option Planes) (s : Planes → Pt) (x : S) :=
  match c x with
  | none => f x
  | some p => e (s p)

variable {f : S → Y} {e : Pt → Y} {c : S → Option Planes} {F : Event}
    (H : Isolated f e c a L t) (hF : LocalComparison a L η F)

include H hF in
theorem changed (x : S) (h : paste f e c (F t) x ≠ f x) :
    f x ∈ region L e ∧ paste f e c (F t) x ∈ region L e := by
  unfold paste at *
  cases hc : c x with
  | none => simp [hc] at h
  | some p =>
    rw [H.original _ _ hc]
    have hne : F t p ≠ baseline a L t p := by
      intro he
      simp [hc,he,H.original _ _ hc] at h
    exact ⟨⟨_,(hF.support t p hne).1,rfl⟩,⟨_,(hF.support t p hne).2,rfl⟩⟩

include H hF in
theorem unchanged {y : Y} (hy : y ∉ region L e) (x : S) :
    paste f e c (F t) x = y ↔ f x = y := by
  by_cases h : paste f e c (F t) x = f x
  · rw [h]
  obtain ⟨h₁,h₂⟩ := changed H hF x h
  exact iff_of_false (fun h => hy (h ▸ h₂)) (fun h => hy (h ▸ h₁))

include H hF in
theorem avoids (y : Y) : NoFourAt (paste f e c (F t)) y := by
  by_cases hy : y ∈ region L e
  · obtain ⟨X,hx,rfl⟩ := hy
    intro p hd hp
    have hl (i) : ∃ r, c (p i) = some r ∧ F t r = X := by
      have hi := hp i
      unfold paste at hi
      cases hc : c (p i) with
      | none =>
        simp only [hc] at hi
        exact (H.separate _ hc ⟨X,hx,hi.symm⟩).elim
      | some r =>
        simp only [hc] at hi
        exact ⟨r,rfl,H.chart hi⟩
    choose r hr he using hl
    have hr' : Function.Injective r := by
      intro i j hij
      exact hd (H.unique _ _ _ (hr i) (by rw [hr,hij]))
    exact hF.avoids t r hr' X he
  · intro p hd hp
    exact H.elsewhere y hy p hd fun i => (unchanged H hF hy (p i)).mp (hp i)

include H in
theorem actual (hL : 0 < L) (he : widthOK L η) (ha : signOK a) (y : Y) :
    NoFourAt (paste f e c (complete hL he a t)) y :=
  avoids H (local_comparison hL he ha) y

/-- Independence of local angular and planar parameters. This uses
pointwise smoothness, so neither chart has to behave well away from the
location in question. Space and time are jointly smooth. Spatial rank
uses derivatives only in the two source variables. -/
theorem rechart {g : ℝ → Plane → Pt} (hg : RegularSheet g)
    {u : ℝ → Plane → Plane} {v : ℝ → Pt → Pt} {p : Plane}
    (hu : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) (t,p))
    (hv : ContDiffAt ℝ ∞ (fun z : ℝ × Pt => v z.1 z.2) (t,g t (u t p)))
    (hi : Function.Injective (fderiv ℝ (u t) p))
    (hj : Function.Injective (fderiv ℝ (v t) (g t (u t p)))) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => v z.1 (g z.1 (u z.1 z.2))) (t,p) ∧
    Function.Injective (fderiv ℝ (fun x => v t (g t (u t x))) p) := by
  refine ⟨hv.comp (t,p) (f := fun z : ℝ × Plane => (z.1,g z.1 (u z.1 z.2))) (contDiffAt_fst.prodMk
    (hg.smooth.contDiffAt.comp (t,p) (contDiffAt_fst.prodMk hu))),?_⟩
  have hu' : ContDiffAt ℝ ∞ (u t) p :=
    hu.comp p (f := fun x => (t,x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hv' : ContDiffAt ℝ ∞ (v t) (g t (u t p)) :=
    hv.comp (g t (u t p)) (f := fun x => (t,x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hg' : ContDiff ℝ ∞ (g t) :=
    hg.smooth.comp (f:=fun x => (t,x)) (contDiff_const.prodMk contDiff_id)
  have huD := hu'.differentiableAt (by simp)
  have hvD := hv'.differentiableAt (by simp)
  have hgD := hg'.differentiable (by simp) (u t p)
  change Function.Injective (fderiv ℝ (v t ∘ g t ∘ u t) p)
  rw [fderiv_comp p hvD (hgD.comp p huD),fderiv_comp p hgD huD]
  exact hj.comp ((hg.rank t (u t p)).comp hi)

/- An optional excluded point is still missed. -/
include H hF in
theorem puncture (y : Y) (hy : y ∉ region L e) (hmiss : ∀ x, f x ≠ y) :
    ∀ x, paste f e c (F t) x ≠ y :=
  fun x h => hmiss x ((unchanged H hF hy x).mp h)

end Pasting
end ChartMovie
end
#print axioms ChartMovie.Pasting.actual
#print axioms ChartMovie.Pasting.rechart
#print axioms ChartMovie.Pasting.puncture
