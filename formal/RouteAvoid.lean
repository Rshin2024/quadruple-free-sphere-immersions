import RouteJet
import RouteIncidence

/-!
# The incidences excluded by perturbing arcs

Between the fixed collars two distinct parameters may coincide only
off the background. A third parameter, even one lying in a fixed initial
collar, is excluded. At the feet the old value is intentionally retained.
-/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

variable {F : Movie} {A : Curves} {m : Sites} {b t q : ℝ}

def pairMap (A : Curves) (m : Sites) (b : ℝ) (i j k : J)
    (z : (ℝ × ℝ × ℝ × ℝ) × Param) : Y × Y :=
  (curve A m b z.2 i z.1.1 z.1.2.1 - A k z.1.1 z.1.2.2.2,
    curve A m b z.2 j z.1.1 z.1.2.2.1 - A k z.1.1 z.1.2.2.2)

theorem smooth_pair (h : SmoothData F A m) (b : ℝ) (i j k : J) :
    ContDiff ℝ ∞ (pairMap A m b i j k) := by
  have hs : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ × ℝ) × Param =>
      A k w.1.1 w.1.2.2.2) :=
    (h.arcs k).comp (f:=fun w : (ℝ × ℝ × ℝ × ℝ) × Param => (w.1.1,w.1.2.2.2))
      (contDiff_fst.fst.prodMk contDiff_fst.snd.snd.snd)
  exact (((smooth_curve h b i).comp (f:=fun w => (w.2,w.1.1,w.1.2.1))
    (contDiff_snd.prodMk (contDiff_fst.fst.prodMk contDiff_fst.snd.fst))).sub hs).prodMk
    (((smooth_curve h b j).comp (f:=fun w => (w.2,w.1.1,w.1.2.2.1))
      (contDiff_snd.prodMk (contDiff_fst.fst.prodMk contDiff_fst.snd.snd.fst))).sub hs)

theorem pair_inj {X : Type*} {u v : X} (hne : u ≠ v) : Injective ![u,v] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hne,hne.symm]

theorem triple_inj {X : Type*} {u v w : X} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    Injective ![u,v,w] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h1,h1.symm,h2,h2.symm,h3,h3.symm]

theorem pair_adjust (A : Curves) (m : Sites) {i j : J} {q r : ℝ}
    (k : J) (s : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo b 1) (hr : r ∈ Ioo b 1) (hne : (i,q) ≠ (j,r)) :
    Control (pairMap A m b i j k) (t,q,r,s) := by
  rintro ⟨v,w⟩
  obtain ⟨D,_,hD⟩ := prescribe_arcs m (k:=2) (b:=b) (by decide) ht 0
    (pair_inj hne) (by intro l; fin_cases l; exact hq; exact hr) ![v,w]
  have hd : cutoff t • adjust m b t D (i,q) = v := hD 0
  have he : cutoff t • adjust m b t D (j,r) = w := hD 1
  refine ⟨D,?_⟩
  intro E x
  have h₁ := curve_add A m b t E D x (i,q)
  have h₂ := curve_add A m b t E D x (j,r)
  rw [hd] at h₁
  rw [he] at h₂
  unfold val at h₁ h₂
  apply Prod.ext
  · change curve A m b (E+x • D) i t q - A k t s =
      curve A m b E i t q - A k t s + x • v
    rw [h₁]
    abel
  · change curve A m b (E+x • D) j t r - A k t s =
      curve A m b E j t r - A k t s + x • w
    rw [h₂]
    abel

def PairClear (A : Curves) (b : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∀ u v : Arc, u.2 ∈ Ioo b 1 → v.2 ∈ Ioo b 1 → u ≠ v →
    ∀ w : Arc, w.2 ≤ b → val A t u = val A t w → val A t v = val A t w → False

theorem pair_ae (h : SmoothData F A m) (hb : b < 1) :
    ∀ᵐ B ∂volume, PairClear (curve A m b B) b := by
  have hd : Module.finrank ℝ (ℝ × ℝ × ℝ × ℝ) < Module.finrank ℝ (Y × Y) := by
    simp [Y,Module.finrank_prod]
  have ha : ∀ᵐ B ∂volume, ∀ i j k z, Control (pairMap A m b i j k) z →
      pairMap A m b i j k (z,B) ≠ 0 :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      avoid (smooth_pair h _ _ _ _) hd
  filter_upwards [ha] with B hB
  rintro t ht ⟨i,q⟩ ⟨j,r⟩ hq hr hne ⟨l,s⟩ hs h1 h2
  have hfix : val (curve A m b B) t (l,s) = A l t s := starts_fixed hb hs A m B l t
  rw [hfix] at h1 h2
  exact hB i j l _ (pair_adjust A m l s ht hq hr hne)
    (Prod.ext (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2))
