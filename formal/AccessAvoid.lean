import AccessGeneric

/-!
# Smooth access paths avoiding every multiple value

Perturb a prescribed smooth arc by a single constant vector times the
relative cutoff. Incidence with one sheet is a square system. Incidence
with two sheets is overdetermined, and its full derivative is onto by
self-transversality of the background. The same parameter also avoids
any prescribed countable set of points.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology
namespace SphereQ.Access

abbrev Arc := ℝ → Y

def shift (γ : Arc) (B : Y) (t : ℝ) : Y := γ t + cutoff t • B

def meeting (f : Map) (γ : Arc) (c : S) (z : ℝ × P) : Y :=
  f (param c z.2) - γ z.1

def incidence (f : Map) (γ : Arc) (c : S) (w : (ℝ × P) × Y) : Y :=
  meeting f (shift γ w.2) c w.1

abbrev Two := ℝ × P × P

def doubleHit (f : Map) (γ : Arc) (c d : S) (w : Two × Y) : Y × Y :=
  (incidence f γ c ((w.1.1,w.1.2.1),w.2),incidence f γ d ((w.1.1,w.1.2.2),w.2))

def Transverse (f : Map) (γ : Arc) : Prop :=
  ∀ i : Bool, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p : P,
    f (param (origin i) p) = γ t → Injective (fderiv ℝ (meeting f γ (origin i)) (t,p))

def Simple (f : Map) (γ : Arc) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, f x = γ t → f y = γ t → x = y

variable {f : Map} {γ : Arc} {c d : S} {t : ℝ} {p q : P}

theorem shift_smooth (hγ : ContDiff ℝ ∞ γ) (B : Y) : ContDiff ℝ ∞ (shift γ B) :=
  hγ.add (cutoff_smooth.smul contDiff_const)

theorem meeting_smooth (hf : Imm f) (hγ : ContDiff ℝ ∞ γ) (c : S) :
    ContDiff ℝ ∞ (meeting f γ c) :=
  ((smooth_patch hf c).comp contDiff_snd).sub (hγ.comp contDiff_fst)

theorem incidence_smooth (hf : Imm f) (hγ : ContDiff ℝ ∞ γ) (c : S) :
    ContDiff ℝ ∞ (incidence f γ c) :=
  ((smooth_patch hf c).comp contDiff_fst.snd).sub
    ((hγ.comp contDiff_fst.fst).add ((cutoff_smooth.comp contDiff_fst.fst).smul contDiff_snd))

theorem doubleHit_smooth (hf : Imm f) (hγ : ContDiff ℝ ∞ γ) (c d : S) :
    ContDiff ℝ ∞ (doubleHit f γ c d) :=
  ((incidence_smooth hf hγ c).comp
    ((contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk contDiff_snd)).prodMk
    ((incidence_smooth hf hγ d).comp
      ((contDiff_fst.fst.prodMk contDiff_fst.snd.snd).prodMk contDiff_snd))

theorem shift_change (γ : Arc) (B v : Y) (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    shift γ (B+s • ((cutoff t)⁻¹ • v)) t = shift γ B t + s • v := by
  unfold shift
  rw [smul_add,smul_comm (cutoff t) s,smul_inv_smul₀ (cutoff_pos ht).ne',add_assoc]

theorem transverse_ae (hf : Imm f) (hγ : ContDiff ℝ ∞ γ) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Y), Transverse f (shift γ B) := by
  have hdim : Module.finrank ℝ (ℝ × P) = Module.finrank ℝ Y := by
    simp [P,Y,Module.finrank_prod]
  unfold Transverse
  apply ae_all_iff.mpr
  intro i
  filter_upwards [regular_values (incidence_smooth hf hγ (origin i)) hdim] with B hB
  intro t ht p he
  apply hB (t,p) (sub_eq_zero.mpr he)
  apply affine_onto (incidence_smooth hf hγ _)
  intro v
  refine ⟨(cutoff t)⁻¹ • (-v),fun s => ?_⟩
  simp only [incidence,meeting]
  rw [shift_change _ _ _ ht,smul_neg]
  abel

theorem path_derivative (hf : Imm f) (γ : Arc) (c : S) (t : ℝ) (p : P)
    (B : Y) (v : P) (D : Y) :
    HasDerivAt (fun r : ℝ => f (param c (p+r • v)) - shift γ (B+r • D) t)
      (derivAt f c p v - cutoff t • D) 0 := by
  have hv : HasDerivAt (fun r : ℝ => p+r • v) v 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul _ _)
  have hD : HasDerivAt (fun r : ℝ => B+r • D) D 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add B).congr_deriv (one_smul _ _)
  have h₁ := ((smooth_patch hf c).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hv (by simp)
  exact h₁.sub ((hD.const_smul (cutoff t)).const_add (γ t))

theorem doubleHit_onto (hf : Imm f) (hγ : ContDiff ℝ ∞ γ) (B : Y)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hh : Spans (derivAt f c p) (derivAt f d q)) :
    Surjective (fderiv ℝ (doubleHit f γ c d) ((t,p,q),B)) := by
  rintro ⟨u,v⟩
  obtain ⟨x,y,he⟩ := hh (u-v)
  let D := (cutoff t)⁻¹ • (derivAt f d q y - v)
  have hD : cutoff t • D = derivAt f d q y - v := smul_inv_smul₀ (cutoff_pos ht).ne' _
  have hd (a b : P) : HasDerivAt (fun r : ℝ => a+r • b) b 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a).congr_deriv (one_smul _ _)
  have hb : HasDerivAt (fun r : ℝ => B+r • D) D 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add B).congr_deriv (one_smul _ _)
  have hpath := ((hasDerivAt_const (0 : ℝ) t).prodMk ((hd p x).prodMk (hd q y))).prodMk hb
  have h₁ := ((doubleHit_smooth hf hγ c d).differentiable (by simp) ((t,p,q),B)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have h₂ := (path_derivative hf γ c t p B x D).prodMk (path_derivative hf γ d t q B y D)
  refine ⟨((0,x,y),D),(h₁.unique h₂).trans ?_⟩
  rw [hD,sub_sub_cancel]
  rw [show derivAt f c p x - (derivAt f d q y - v) =
    derivAt f c p x - derivAt f d q y + v by abel, he,sub_add_cancel]

theorem simple_ae (hf : Imm f) (hp : Pairs f) (hγ : ContDiff ℝ ∞ γ) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Y), Simple f (shift γ B) := by
  have hd : Module.finrank ℝ Two < Module.finrank ℝ (Y × Y) := by
    norm_num [Two,Y,P,Module.finrank_prod]
  have ha : ∀ᵐ B ∂(Measure.addHaar : Measure Y), ∀ i j : Bool, ∀ z,
      Surjective (fderiv ℝ (doubleHit f γ (origin i) (origin j)) (z,B)) →
        doubleHit f γ (origin i) (origin j) (z,B) ≠ 0 :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      no_values (doubleHit_smooth hf hγ _ _) hd
  filter_upwards [ha] with B hb
  intro t ht x y hx hy
  by_contra hn
  obtain ⟨i,hi⟩ := atlas x
  obtain ⟨j,hj⟩ := atlas y
  let p := chartAt P (origin i) x
  let q := chartAt P (origin j) y
  have he : param (origin i) p = x := (chartAt P _).left_inv hi
  have he' : param (origin j) q = y := (chartAt P _).left_inv hj
  have hspan := hp i j p q (by rw [he,he']; exact hn) (by rw [he,he',hx,hy])
  apply hb i j (t,p,q) (doubleHit_onto hf hγ B ht hspan)
  simp only [doubleHit,incidence,meeting,he,he',hx,hy,sub_self,Prod.mk_zero_zero]

theorem point_ae (hγ : ContDiff ℝ ∞ γ) (a : Y) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Y), ∀ t ∈ Ioo (0 : ℝ) 1, shift γ B t ≠ a := by
  let g := fun z : ℝ × Y => shift γ z.2 z.1 - a
  have hs : ContDiff ℝ ∞ g := ((hγ.comp contDiff_fst).add
    ((cutoff_smooth.comp contDiff_fst).smul contDiff_snd)).sub contDiff_const
  have hd : Module.finrank ℝ ℝ < Module.finrank ℝ Y := by
    norm_num [Y,Module.finrank_prod]
  filter_upwards [no_values hs hd] with B hb
  intro t ht he
  have hi : Surjective (fderiv ℝ g (t,B)) := by
    apply affine_onto hs
    intro v
    refine ⟨(cutoff t)⁻¹ • v,fun s => ?_⟩
    unfold g
    rw [shift_change _ _ _ ht]
    abel
  exact hb t hi (sub_eq_zero.mpr he)

theorem avoid_ae (hγ : ContDiff ℝ ∞ γ) {u : U} (hu : uᶜ.Countable) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Y), ∀ t ∈ Ioo (0 : ℝ) 1, shift γ B t ∈ u := by
  have : Countable ↥uᶜ := hu.to_subtype
  have h : ∀ᵐ B ∂(Measure.addHaar : Measure Y), ∀ a : ↥uᶜ, ∀ t ∈ Ioo (0 : ℝ) 1,
      shift γ B t ≠ a.val := ae_all_iff.mpr fun a => point_ae hγ a.val
  filter_upwards [h] with B hb
  intro t ht
  by_contra hn
  exact hb ⟨_,hn⟩ t ht rfl

end SphereQ.Access
end
#print axioms SphereQ.Access.simple_ae
#print axioms SphereQ.Access.transverse_ae
