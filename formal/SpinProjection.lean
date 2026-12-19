import SpinPolynomial

/-!
# The range of the recovery matrix

For a rotation R, the matrix P = recover R satisfies P² = 4P.
We prove the stronger polynomial identity before using orthogonality
or the determinant sign. A sum of squares then shows P = 4 q qᵀ for
every unit vector q in its range.
-/

noncomputable section
open Matrix
namespace SphereQ.SpinData

theorem recover_square_entry (R : ArrayM 3) (i j : Fin 4) :
    (recover R * recover R) i j =
      4 * recover R i j + 2 * (recover R.adjugateᵀ i j - recover R i j) +
        ((∑ a : Fin 3, ∑ b : Fin 3, R a b ^ 2) - 3) * (1 : ArrayM 4) i j := by
  rw [Matrix.adjugate_fin_three,Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [recover,Fin.sum_univ_three] <;> ring

variable {A : Mat} {q : W}

theorem recover_square (h : Rot A) :
    recover (entries A) * recover (entries A) = (4 : ℝ) • recover (entries A) := by
  ext i j
  rw [recover_square_entry,rotation_cofactors h,transpose_transpose,rotation_norm h]
  simp

theorem recover_norm (h : Rot A) :
    ∑ i : Fin 4, ∑ j : Fin 4, (recover (entries A) i j)^2 = 16 := by
  have he (i : Fin 4) :
      (∑ j : Fin 4, (recover (entries A) i j)^2) = 4 * recover (entries A) i i := by
    calc
      _ = (recover (entries A) * recover (entries A)) i i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [recover_symmetric _ j i,pow_two]
      _ = _ := by rw [recover_square h]; rfl
  simp_rw [he]
  rw [← Finset.mul_sum,recover_trace]
  norm_num

theorem pick_apply (A : Mat) (v : W) :
    (pick A v).ofLp = recover (entries A) *ᵥ v.ofLp :=
  realize_apply (recover (entries A)) v

theorem recover_range (h : Rot A) (hv : q ∈ Set.range (pick A)) :
    recover (entries A) *ᵥ q.ofLp = (4 : ℝ) • q.ofLp := by
  obtain ⟨v,rfl⟩ := hv
  rw [pick_apply,Matrix.mulVec_mulVec,recover_square h,Matrix.smul_mulVec]

/-- Equality case of the sum-of-squares bound for a unit eigenvector.
Only the matrix norm and this single eigenvector are needed. -/
theorem rank_one_of_norm {P : ArrayM 4}
    (hn : ∑ i : Fin 4, ∑ j : Fin 4, (P i j)^2 = 16)
    (he : P *ᵥ q.ofLp = (4 : ℝ) • q.ofLp) (hq : ‖q‖ = 1) :
    ∀ i j, P i j = 4 * q i * q j := by
  have hu : ∑ i : Fin 4, q i ^ 2 = 1 := by
    rw [Fin.sum_univ_four,← norm_coords,hq,one_pow]
  have h1 : ∑ i : Fin 4, ∑ j : Fin 4, P i j * q i * q j = 4 := by
    calc
      _ = ∑ i : Fin 4, q i * (P *ᵥ q.ofLp) i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change P i j * q i * q j = q i * (P i j * q j)
        ring
      _ = ∑ i : Fin 4, 4 * q i ^ 2 := by
        rw [he]
        apply Finset.sum_congr rfl
        intro i _
        change q i * (4 * q i) = 4 * q i ^ 2
        ring
      _ = 4 := by rw [← Finset.mul_sum,hu,mul_one]
  have h0 : ∑ i : Fin 4, ∑ j : Fin 4, (P i j - 4*q i*q j)^2 = 0 := by
    have hterm (i j : Fin 4) : (P i j - 4*q i*q j)^2 =
        P i j ^ 2 - 8 * (P i j * q i * q j) + 16 * (q i ^ 2 * q j ^ 2) := by ring
    simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [hn,h1,hu]
    norm_num [hu]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (P i j - 4*q i*q j)))).mp h0
  intro i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (P i j - 4*q i*q j))).mp (hi i (Finset.mem_univ i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hj j (Finset.mem_univ j)))

theorem recover_rank_one (h : Rot A) (hv : q ∈ Set.range (pick A)) (hq : ‖q‖ = 1) :
    ∀ i j, recover (entries A) i j = 4 * q i * q j :=
  rank_one_of_norm (recover_norm h) (recover_range h hv) hq

end SphereQ.SpinData
