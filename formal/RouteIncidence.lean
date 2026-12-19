import RouteSard

/-!
# Incidences involving free arc stations and background points

k free stations, r free background preimages and n specified feet are
constrained to have a common image. Their parameter count, including
time and the image value, is 4+k+2r. The dimension of the residuals is
3(k+r+n). The strict inequality is sufficient for relative avoidance.
-/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

abbrev Config (k r : ℕ) := ℝ × (Fin k → ℝ) × (Fin r → P) × Y
abbrev Resid (k r n : ℕ) := (Fin k → Y) × (Fin r → Y) × (Fin n → Y)

variable {k r n : ℕ} {F : Movie} {A : Curves} {m : Sites} {b : ℝ}

def equations (F : Movie) (A : Curves) (m : Sites) (b : ℝ) (j : Fin k → J)
    (c : Fin r → Bool) (l : Fin n → J) (z : Config k r × Param) : Resid k r n :=
  (fun i => curve A m b z.2 (j i) z.1.1 (z.1.2.1 i) - z.1.2.2.2,
   fun i => vary F z.2.1 z.1.1 (SphereQ.param (origin (c i)) (z.1.2.2.1 i)) - z.1.2.2.2,
   fun i => vary F z.2.1 z.1.1 (m (l i) z.1.1) - z.1.2.2.2)

theorem equations_smooth (h : SmoothData F A m) (b : ℝ) (j : Fin k → J)
    (c : Fin r → Bool) (l : Fin n → J) :
    ContDiff ℝ ∞ (equations F A m b j c l) := by
  let X := Config k r × Param
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) (ContDiff.prodMk (contDiff_pi.mpr ?_)
    (contDiff_pi.mpr ?_))
  · intro i
    have hs : ContDiff ℝ ∞ (fun z : X => (z.2,z.1.1,z.1.2.1 i)) :=
      contDiff_snd.prodMk (contDiff_fst.fst.prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd.fst))
    exact ((smooth_curve h b (j i)).comp hs).sub contDiff_fst.snd.snd.snd
  · intro i
    have hs : ContDiff ℝ ∞ (fun z : X => ((z.2.1,z.1.1),z.1.2.2.1 i)) :=
      (contDiff_snd.fst.prodMk contDiff_fst.fst).prodMk
        ((contDiff_apply ℝ P i).comp contDiff_fst.snd.snd.fst)
    exact ((vary_joint h.background (origin (c i))).comp hs).sub contDiff_fst.snd.snd.snd
  · intro i
    have hs : ContDiff ℝ ∞ (fun z : X => (z.2,z.1.1)) :=
      contDiff_snd.prodMk contDiff_fst.fst
    exact ((smooth_background_site h (l i)).comp hs).sub contDiff_fst.snd.snd.snd

theorem prescribe_sum {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hn : r+n ≤ 5)
    {x : Fin r → S} {y : Fin n → S} (h : Injective (Sum.elim x y))
    (v : Fin r → Y) (w : Fin n → Y) : ∃ B : Coeff,
      (∀ i, cutoff t • B (feature (x i).val) = v i) ∧
      (∀ i, cutoff t • B (feature (y i).val) = w i) := by
  let e : Fin (r+n) ≃ (Fin r ⊕ Fin n) := finSumFinEquiv.symm
  obtain ⟨B,hB⟩ := adjustable_onto hn ht (h.comp e.injective) ((Sum.elim v w) ∘ e)
  have hh (i : Fin r ⊕ Fin n) :
      cutoff t • B (feature (Sum.elim x y i).val) = Sum.elim v w i := by
    obtain ⟨z,rfl⟩ := e.surjective i
    exact congrFun hB z
  exact ⟨B,fun i => hh (.inl i),fun i => hh (.inr i)⟩

theorem control_equations (F : Movie) (A : Curves) (m : Sites)
    (hk : k ≤ 5) (hn : r+n ≤ 5)
    {j : Fin k → J} {c : Fin r → Bool} {l : Fin n → J} {z : Config k r}
    (ht : z.1 ∈ Ioo (0:ℝ) 1)
    (ha : Injective (fun i => (j i,z.2.1 i)))
    (hq : ∀ i, z.2.1 i ∈ Ioo b 1)
    (hx : Injective (Sum.elim (fun i => SphereQ.param (origin (c i)) (z.2.2.1 i))
      (fun i => m (l i) z.1))) : Control (equations F A m b j c l) z := by
  rintro ⟨v,w,u⟩
  obtain ⟨B,hB₁,hB₂⟩ := prescribe_sum ht hn hx w u
  obtain ⟨D,hD,hv⟩ := prescribe_arcs m hk ht B ha hq v
  refine ⟨D,?_⟩
  intro E s
  apply Prod.ext
  · funext i
    have h' := curve_add A m b z.1 E D s (j i,z.2.1 i)
    simp only [equations,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply]
    unfold val at h'
    rw [h',hv]
    abel
  apply Prod.ext
  · funext i
    simp only [equations,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply]
    rw [← show (E+s • D).1 = E.1 + s • D.1 from rfl,vary_add,hD,hB₁]
    abel
  · funext i
    simp only [equations,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply]
    rw [vary_add,hD,hB₂]
    abel

/-- Incidences involve distinct *parameters*, not necessarily distinct
labels. Fixed feet in the last group count as background points. -/
def Separate (k r n : ℕ) (F : Movie) (A : Curves) (m : Sites) (b : ℝ) : Prop :=
  ∀ (t : ℝ), t ∈ Ioo (0:ℝ) 1 → ∀ (a : Fin k → Arc), Injective a →
    (∀ i, (a i).2 ∈ Ioo b 1) → ∀ (p : Fin r → S) (l : Fin n → J),
    Injective (Sum.elim p (fun i => m (l i) t)) → ∀ Y,
    (∀ i, val A t (a i) = Y) → (∀ i, F t (p i) = Y) →
    (∀ i, F t (m (l i) t) = Y) → False

theorem separate_ae (h : SmoothData F A m) (b : ℝ) (hk : k ≤ 5) (hn : r+n ≤ 5)
    (hd : 4+k+2*r < 3*(k+r+n)) :
    ∀ᵐ B ∂volume, Separate k r n (vary F B.1) (curve A m b B) m b := by
  have hm : Module.finrank ℝ (Config k r) < Module.finrank ℝ (Resid k r n) := by
    simp only [Config,Resid,Y,P,Module.finrank_prod,Module.finrank_pi_fintype,
      Module.finrank_self,finrank_euclideanSpace_fin,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,smul_eq_mul]
    omega
  have hav : ∀ᵐ B ∂volume, ∀ (j : Fin k → J) (c : Fin r → Bool) (l : Fin n → J)
      (x : Config k r), Control (equations F A m b j c l) x →
      equations F A m b j c l (x,B) ≠ 0 :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun c => ae_all_iff.mpr fun l =>
      avoid (equations_smooth h b j c l) hm
  filter_upwards [hav] with B hB
  intro t ht a ha hq p l hp Z h1 h2 h3
  choose c hc using fun i => GP.atlas (p i)
  let q (i : Fin r) := chartAt P (origin (c i)) (p i)
  have eq : (fun i => SphereQ.param (origin (c i)) (q i)) = p :=
    funext fun i => (chartAt P _).left_inv (hc i)
  let j (i : Fin k) := (a i).1
  let x : Config k r := (t,fun i => (a i).2,q,Z)
  apply hB j c l x
  · apply control_equations F A m hk hn ht ha hq
    change Injective (Sum.elim (fun i => SphereQ.param (origin (c i)) (q i))
      (fun i => m (l i) t))
    rwa [eq]
  · apply Prod.ext
    · funext i
      exact sub_eq_zero.mpr (h1 i)
    apply Prod.ext
    · funext i
      apply sub_eq_zero.mpr
      exact (congrArg (vary F B.1 t) (congrFun eq i)).trans (h2 i)
    · exact funext fun i => sub_eq_zero.mpr (h3 i)

end SphereQ.Route
end
#print axioms SphereQ.Route.separate_ae
