import SphereEvents

/-!
# A finite-dimensional perturbation with independent point values

A coefficient array acts linearly on the products of five homogeneous
coordinates (1,x₁,x₂,x₃). Each product of five affine functions is a
linear functional on that array of products. For every ordered list of
at most five distinct points we construct interpolation polynomials by
multiplying factors 1 − ⟪x,y⟫ that vanish at exactly the unwanted points
of the unit sphere.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SphereQ.GP

abbrev Word := Fin 5 → Fin 4
abbrev Features := Word → ℝ
abbrev Coeff := Features →L[ℝ] Y

def homogeneous (x : V) : Fin 4 → ℝ := ![1,x 0,x 1,x 2]
def feature (x : V) : Features := fun w => ∏ j, homogeneous x (w j)

theorem homogeneous_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x => homogeneous x i) := by
  fin_cases i
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff

theorem feature_smooth : ContDiff ℝ ∞ feature := by
  apply contDiff_pi.mpr
  intro w
  exact contDiff_prod (f := fun j x => homogeneous x (w j)) (fun _ _ => homogeneous_smooth _)

theorem feature_sphere : ContMDiff (𝓡 2) 𝓘(ℝ,Features) ∞ (fun x : S => feature x.val) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact feature_smooth.contMDiff.comp contMDiff_coe_sphere

def factors (c : Fin 5 → Fin 4 → ℝ) : Features →L[ℝ] ℝ :=
  ∑ w : Word, (∏ j, c j (w j)) • (ContinuousLinearMap.proj w : Features →L[ℝ] ℝ)

theorem factors_apply (c : Fin 5 → Fin 4 → ℝ) (x : V) :
    factors c (feature x) = ∏ j, ∑ i, c j i * homogeneous x i := by
  rw [Fintype.prod_sum, factors, sum_apply]
  simp only [Finset.prod_mul_distrib,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,feature]

def separating (y : S) : Fin 4 → ℝ := ![1,-y.val 0,-y.val 1,-y.val 2]
def constant : Fin 4 → ℝ := ![1,0,0,0]

theorem separating_eval (x y : S) :
    (∑ i, separating y i * homogeneous x.val i) = 1 - ⟪x.val,y.val⟫ := by
  rw [Fin.sum_univ_four,PiLp.inner_apply,Fin.sum_univ_three]
  simp [separating,homogeneous]
  ring

theorem constant_eval (x : S) : (∑ i, constant i * homogeneous x.val i) = 1 := by
  simp [Fin.sum_univ_four,constant,homogeneous]

theorem separating_zero (x y : S) :
    (∑ i, separating y i * homogeneous x.val i) = 0 ↔ x = y := by
  rw [separating_eval,sub_eq_zero,eq_comm,
    inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)]
  exact Subtype.ext_iff.symm

variable {k : ℕ} {p : Fin k → S}

/-- The value at the selected point is nonzero, with zero values at
all the other members of the tuple. -/
theorem selector (hk : k ≤ 5) (hp : Injective p) (i : Fin k) :
    ∃ L : Features →L[ℝ] ℝ, L (feature (p i).val) ≠ 0 ∧
      ∀ j, j ≠ i → L (feature (p j).val) = 0 := by
  let c := fun r : Fin 5 =>
    if h : r.val < k then
      if (⟨r.val,h⟩ : Fin k) = i then constant else separating (p ⟨r.val,h⟩)
    else constant
  refine ⟨factors c,?_,?_⟩
  · rw [factors_apply]
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    unfold c
    split
    · split
      · rw [constant_eval]; exact one_ne_zero
      · rename_i h
        exact mt (separating_zero _ _).mp (hp.ne (Ne.symm h))
    · rw [constant_eval]; exact one_ne_zero
  · intro j hj
    rw [factors_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (j.castLE hk))
    have h : c (j.castLE hk) = separating (p j) := by
      simp [c,j.isLt,hj]
    rw [h]
    exact (separating_zero _ _).mpr rfl

theorem interpolation (hk : k ≤ 5) (hp : Injective p) (v : Fin k → Y) :
    ∃ B : Coeff, ∀ i, B (feature (p i).val) = v i := by
  choose L hn hz using selector hk hp
  let B := fun i => (L i).smulRight ((L i (feature (p i).val))⁻¹ • v i)
  refine ⟨∑ i, B i,fun i => ?_⟩
  rw [sum_apply, Finset.sum_eq_single i]
  · exact smul_inv_smul₀ (hn i) (v i)
  · intro j _ hji
    simp [B,hz j i hji.symm]
  · simp

/-- Positive on the open interval and zero on both closed tails. -/
def cutoff (t : ℝ) := Real.smoothTransition t * Real.smoothTransition (1-t)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem cutoff_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < cutoff t :=
  mul_pos (Real.smoothTransition.pos_of_pos ht.1)
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.2))

theorem cutoff_off {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : cutoff t = 0 := by
  unfold cutoff
  by_cases h : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h,zero_mul]
  · have h' : 1 ≤ t := le_of_not_gt fun h' => ht ⟨lt_of_not_ge h,h'⟩
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'),mul_zero]

def vary (F : Movie) (B : Coeff) : Movie :=
  fun t x => F t x + cutoff t • B (feature x.val)

theorem vary_smooth {F : Movie} (h : Smooth F) (B : Coeff) : Smooth (vary F B) :=
  ContMDiff.add h ((cutoff_smooth.contMDiff.comp contMDiff_fst).smul
    ((B.contDiff.contMDiff.comp feature_sphere).comp contMDiff_snd))

theorem vary_zero (F : Movie) : vary F 0 = F := by
  funext t x
  simp [vary]

theorem vary_off (F : Movie) (B : Coeff) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    vary F B t = F t := by
  funext x
  simp [vary,cutoff_off ht]

end SphereQ.GP
end
#print axioms SphereQ.GP.interpolation
