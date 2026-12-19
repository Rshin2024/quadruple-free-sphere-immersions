import EversionLowerIncidence
import EversionLowerEnds

/-!
# Regular one-tie systems and absence of two simultaneous ties

The single-gap problem is square. Two distinct gaps are independent
linear equations on the four heights, giving one more equation than
unknown. Parametric regularity thus excludes all common zeros.
-/
noncomputable section
open Set Filter Function Module MeasureTheory
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity.Variation
open Loops

def difference (i : Fin 3) : Heights →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i.succ : Heights →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj i.castSucc : Heights →L[ℝ] ℝ)

def increments (b : Fin 3 → ℝ) : Heights :=
  ![0,b 0,b 0 + b 1,b 0 + b 1 + b 2]

theorem difference_increments (b : Fin 3 → ℝ) (i : Fin 3) :
    difference i (increments b) = b i := by
  change increments b i.succ - increments b i.castSucc = _
  fin_cases i <;> simp [increments]

theorem difference_onto (i : Fin 3) : Surjective (difference i) :=
  fun x => ⟨increments (fun _ => x),difference_increments _ i⟩

theorem pair_onto {i j : Fin 3} (hne : i ≠ j) :
    Surjective ((difference i).prod (difference j)) := by
  rintro ⟨x,y⟩
  let b := fun k => if k = i then x else y
  exact ⟨increments b,Prod.ext (by rw [ContinuousLinearMap.prod_apply]; simp [difference_increments,b])
    (by rw [ContinuousLinearMap.prod_apply]; simp [difference_increments,b,hne.symm])⟩

theorem domain_dim : finrank ℝ E = 17 := by
  simp [E,Points,V,Y,finrank_prod,finrank_pi_fintype]

theorem range_dim : finrank ℝ Z = 16 := by
  simp [Z,Y,finrank_prod,finrank_pi_fintype]

variable {F G : Movie} {H : Sheet}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem rank_ae (hd : Deformation F G H) (L : Heights →L[ℝ] W)
    (hl : Surjective L) (hw : 0 < finrank ℝ W) :
    ∀ᵐ d ∂μ, ∀ z ∈ region, z.1 ∈ Ioo (0:ℝ) 1 → z.2.1 ∈ Ioo (0:ℝ) 1 →
      residual (adjust H d) z = 0 → L (values (altitude d) z) = 0 →
      Surjective (fderiv ℝ (fun x =>
        (residual (adjust H d) x,L (values (altitude d) x))) z) := by
  let T := (ContinuousLinearMap.fst ℝ Z Heights).prod
    (L.comp (ContinuousLinearMap.snd ℝ Z Heights))
  have ht : Surjective T := by
    rintro ⟨r,w⟩
    obtain ⟨a,rfl⟩ := hl w
    exact ⟨(r,a),rfl⟩
  let Ω : Set X := region ×ˢ univ
  have ho : IsOpen Ω := open_region.prod isOpen_univ
  have hs : ContDiffOn ℝ ∞ (T ∘ incidence H) Ω := by
    rintro ⟨z,d⟩ hr
    exact (T.contDiff.contDiffAt.comp (z,d) (joint hd hr.1 d)).contDiffWithinAt
  have hn : finrank ℝ E ≤ finrank ℝ (Z × W) := by
    rw [domain_dim,finrank_prod,range_dim]
    omega
  filter_upwards [Boundary.regular_ae ho hs hn] with d hd'
  intro z hr hu hv he hg
  have hR := (joint hd hr d).differentiableAt (by simp)
  have ht' : Surjective (fderiv ℝ (T ∘ incidence H) (z,d)) := by
    rw [(T.hasFDerivAt.comp (z,d) hR.hasFDerivAt).fderiv]
    exact ht.comp (onto hd hr hu hv he)
  exact hd' z ⟨hr,mem_univ _⟩ (Prod.ext he hg) ht'

theorem first_tie (hd : Deformation F G H) :
    ∀ᵐ d ∂μ, ∀ i, ∀ z ∈ region, z.1 ∈ Ioo (0:ℝ) 1 → z.2.1 ∈ Ioo (0:ℝ) 1 →
      residual (adjust H d) z = 0 → gap (altitude d) i z = 0 →
      Injective ((fderiv ℝ (residual (adjust H d)) z).prod
        (fderiv ℝ (gap (altitude d) i) z)) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [rank_ae hd (difference i) (difference_onto i) (by simp)] with d hd'
  intro z hr hu hv he hg
  have ht : Surjective (fderiv ℝ
      (fun x => (residual (adjust H d) x,gap (altitude d) i x)) z) := hd' z hr hu hv he hg
  have hs : ContDiffAt ℝ ∞ (fun x =>
      (residual (adjust H d) x,values (altitude d) x)) z :=
    (joint hd hr d).comp z (f:=fun x => (x,d)) (contDiffAt_id.prodMk contDiffAt_const)
  have hg' : DifferentiableAt ℝ (gap (altitude d) i) z :=
    ((difference i).contDiff.contDiffAt.comp z hs.snd).differentiableAt (by simp)
  rw [((hs.fst.differentiableAt (by simp)).hasFDerivAt.prodMk hg'.hasFDerivAt).fderiv] at ht
  have hn : finrank ℝ E = finrank ℝ (Z × ℝ) := by
    rw [domain_dim,finrank_prod,range_dim,finrank_self]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn
    (f := ((fderiv ℝ (residual (adjust H d)) z).prod
      (fderiv ℝ (gap (altitude d) i) z)).toLinearMap)).mpr ht

theorem second_tie (hd : Deformation F G H) :
    ∀ᵐ d ∂μ, ∀ i j, ∀ z ∈ region, z.1 ∈ Ioo (0:ℝ) 1 → z.2.1 ∈ Ioo (0:ℝ) 1 →
      residual (adjust H d) z = 0 → gap (altitude d) i z = 0 →
      gap (altitude d) j z = 0 → i = j := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact ae_of_all _ fun _ _ _ _ _ _ _ _ => h
  have hw : 0 < finrank ℝ (ℝ × ℝ) := by simp [finrank_prod]
  let L := (difference i).prod (difference j)
  filter_upwards [rank_ae hd L (pair_onto h) hw] with d hd'
  intro z hr hu hv he hi hj
  let K := fderiv ℝ (fun x =>
    (residual (adjust H d) x,L (values (altitude d) x))) z
  have hk : Surjective K := hd' z hr hu hv he (Prod.ext hi hj)
  have hn := LinearMap.finrank_le_finrank_of_surjective (f:=K.toLinearMap) hk
  rw [domain_dim,finrank_prod,range_dim,finrank_prod,finrank_self] at hn
  omega

end SphereQ.Parity.Variation

namespace SphereQ.Parity
open Variation

theorem perturbation : Perturbation := by
  rintro F G hf hg ht hu _ _ ⟨H,hd⟩
  obtain ⟨d,⟨h₁,h₂,h₃,h₄⟩,hd'⟩ := Boundary.exists_near
    ((first_tie hd).and ((second_tie hd).and ((distinguishes_ae hf ht).and
      (distinguishes_ae hg hu)))) (adjust_near hd)
  exact ⟨adjust H d,altitude d,hd',altitude_smooth d,separated_ends hd' h₃ h₄,
    fun z hr hs ht he i => h₁ i z hr hs ht he,
    fun z hr hs ht he i j => h₂ i j z hr hs ht he⟩

end SphereQ.Parity
end
#print axioms SphereQ.Parity.perturbation

