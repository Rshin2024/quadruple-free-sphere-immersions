import PulseLink
import AccessSard

/-!
# Generic imaginary parts with distinct zero times

One polynomial perturbation, with cutoff at both endpoints, handles
the single and double incidence problems. A single zero imposes three
equations in dimension three. Two distinct zeros at a common time
impose six equations in dimension five. In each system the coefficient
directions alone are onto.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology MeasureTheory
open GP (vary Coeff feature origin cutoff)
open scoped Manifold ContDiff

def single (F : Movie) (c : S) (z : Chart × Coeff) :=
  vary F z.2 z.1.1 (param c z.1.2)

abbrev Double := ℝ × P × P
def double (F : Movie) (c d : S) (z : Double × Coeff) :=
  (single F c ((z.1.1,z.1.2.1),z.2),single F d ((z.1.1,z.1.2.2),z.2))

def RegularZero (F : Movie) : Prop :=
  ∀ i : Bool, ∀ t ∈ Ioo (0:ℝ) 1, ∀ p, F t (param (origin i) p) = 0 →
    Injective (fderiv ℝ (fun z : Chart => F z.1 (param (origin i) z.2)) (t,p))

def UniqueZero (F : Movie) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∀ x y, F t x = 0 → F t y = 0 → x = y

variable {F : Movie} {t : ℝ}

theorem single_smooth (h : Smooth F) (c : S) : ContDiff ℝ ∞ (single F c) :=
  (GP.vary_joint h c).comp
    (f := fun z : Chart × Coeff => ((z.2,z.1.1),z.1.2))
    ((contDiff_snd.prodMk contDiff_fst.fst).prodMk contDiff_fst.snd)

theorem double_smooth (h : Smooth F) (c d : S) : ContDiff ℝ ∞ (double F c d) :=
  ((single_smooth h c).comp
    (f := fun z : Double × Coeff => ((z.1.1,z.1.2.1),z.2))
    ((contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk contDiff_snd)).prodMk
  ((single_smooth h d).comp
    (f := fun z : Double × Coeff => ((z.1.1,z.1.2.2),z.2))
    ((contDiff_fst.fst.prodMk contDiff_fst.snd.snd).prodMk contDiff_snd))

theorem change_value (ht : t ∈ Ioo (0:ℝ) 1) (B C : Coeff) (r : ℝ) (x : S)
    (v : Y) (he : C (feature x.val) = (cutoff t)⁻¹ • v) :
    vary F (B+r • C) t x = vary F B t x + r • v := by
  simp only [vary,add_apply,smul_apply,he,smul_add]
  rw [smul_comm (cutoff t) r,smul_inv_smul₀ (GP.cutoff_pos ht).ne',add_assoc]

theorem single_onto (h : Smooth F) (ht : t ∈ Ioo (0:ℝ) 1) (c : S) (p : P) (B : Coeff) :
    Surjective (fderiv ℝ (single F c) ((t,p),B)) := by
  apply Access.affine_onto (single_smooth h _)
  intro v
  have hin : Injective (fun _ : Fin 1 => param c p) := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨C,hC⟩ := GP.interpolation (by decide) hin (fun _ => (cutoff t)⁻¹ • v)
  exact ⟨C,fun r => change_value ht B C r _ _ (hC 0)⟩

theorem double_onto (h : Smooth F) (ht : t ∈ Ioo (0:ℝ) 1) (c d : S) (p q : P)
    (hne : param c p ≠ param d q) (B : Coeff) :
    Surjective (fderiv ℝ (double F c d) ((t,p,q),B)) := by
  apply Access.affine_onto (double_smooth h _ _)
  rintro ⟨v,w⟩
  have hin : Injective ![param c p,param d q] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hne,hne.symm]
  obtain ⟨C,hC⟩ := GP.interpolation (by decide) hin ![(cutoff t)⁻¹ • v,(cutoff t)⁻¹ • w]
  exact ⟨C,fun r => Prod.ext (change_value ht B C r _ _ (hC 0))
    (change_value ht B C r _ _ (hC 1))⟩

theorem single_ae (h : Smooth F) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), RegularZero (vary F B) := by
  have hd : Module.finrank ℝ Chart = Module.finrank ℝ Y := by
    simp [Chart,Y,P,Module.finrank_prod]
  unfold RegularZero
  apply ae_all_iff.mpr
  intro i
  filter_upwards [Access.regular_values (single_smooth h (origin i)) hd] with B hB
  exact fun t ht p he => hB (t,p) he (single_onto h ht _ _ B)

theorem double_ae (h : Smooth F) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), UniqueZero (vary F B) := by
  have hd : Module.finrank ℝ Double < Module.finrank ℝ (Y × Y) := by
    norm_num [Double,Y,P,Module.finrank_prod]
  have ha : ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), ∀ i j : Bool, ∀ z,
      Surjective (fderiv ℝ (double F (origin i) (origin j)) (z,B)) →
        double F (origin i) (origin j) (z,B) ≠ 0 :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      Access.no_values (double_smooth h _ _) hd
  filter_upwards [ha] with B hB
  intro t ht x y hx hy
  obtain ⟨i,hi⟩ := GP.atlas x
  obtain ⟨j,hj⟩ := GP.atlas y
  let p := chartAt P (origin i) x
  let q := chartAt P (origin j) y
  have h1 : param (origin i) p = x := (chartAt P _).left_inv hi
  have h2 : param (origin j) q = y := (chartAt P _).left_inv hj
  by_contra hn
  apply hB i j (t,p,q) (double_onto h ht _ _ _ _ (by rwa [h1,h2]) B)
  exact Prod.ext (show vary F B t (param (origin i) p) = 0 by rwa [h1])
    (show vary F B t (param (origin j) q) = 0 by rwa [h2])

end SphereQ.Loops.Pulse
