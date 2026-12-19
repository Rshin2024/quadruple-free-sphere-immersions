import SpinProjection

/-!
# Polynomial quaternion rotations and recovery of the spin line

Every rotation has a nonzero symmetric recovery operator. Its range
is a line, and either of the two unit vectors on that line gives the
original rotation. Both polynomial maps are smooth on the ambient
vector spaces, including at the zero quaternion.
-/

noncomputable section
open Matrix
open scoped ContDiff RealInnerProductSpace
namespace SphereQ
open SpinData

variable {A : Mat} {q v w : W}

theorem spin_apply (q : W) (x : V) : (spin q x).ofLp = quaternion q *ᵥ x.ofLp :=
  realize_apply (quaternion q) x

theorem spin_rotation (hq : ‖q‖ = 1) : Rot (spin q) := by
  constructor
  · intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,star_trivial,spin_apply,spin_apply,Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,quaternion_gram,hq]
    simp
  · rw [← entries_det,spin_entries,quaternion_det,hq]
    norm_num

theorem pick_nonzero (A : Mat) : ∃ v : W, pick A v ≠ 0 := by
  by_contra! h
  have hz (i : Fin 4) : recover (entries A) i i = 0 := by
    rw [← pick_entries,entries_apply,h]
    rfl
  have he := recover_trace (entries A)
  simp [hz] at he

theorem pick_on_unit (h : Rot A) (hv : q ∈ Set.range (pick A)) (hq : ‖q‖ = 1) (w : W) :
    pick A w = (4 * (q.ofLp ⬝ᵥ w.ofLp)) • q := by
  apply PiLp.ext
  intro i
  rw [pick_apply,Matrix.mulVec_apply,PiLp.smul_apply,smul_eq_mul]
  unfold dotProduct
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change recover (entries A) i j * w j = 4 * (q j * w j) * q i
  rw [recover_rank_one h hv hq]
  ring

theorem normalized_pick (hne : pick A v ≠ 0) :
    (‖pick A v‖⁻¹ • pick A v) ∈ Set.range (pick A) ∧
    ‖‖pick A v‖⁻¹ • pick A v‖ = 1 := by
  refine ⟨⟨‖pick A v‖⁻¹ • v,by rw [map_smul]⟩,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem pick_lines (h : Rot A) : SpinLines (pick A) := by
  refine ⟨pick_nonzero A,fun v w hne => ?_⟩
  obtain ⟨hv,hq⟩ := normalized_pick hne
  rw [pick_on_unit h hv hq w,smul_smul]
  exact ⟨_,rfl⟩

theorem recover_injective : Function.Injective recover := by
  intro M N h
  have hh (i j : Fin 4) := congrArg (fun P : ArrayM 4 => P i j) h
  have h00 := hh 0 0
  have h11 := hh 1 1
  have h22 := hh 2 2
  have h33 := hh 3 3
  have h01 := hh 0 1
  have h02 := hh 0 2
  have h03 := hh 0 3
  have h12 := hh 1 2
  have h13 := hh 1 3
  have h23 := hh 2 3
  simp [recover] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem spin_pick (h : Rot A) {q : W} (hv : q ∈ Set.range (pick A)) (hq : ‖q‖ = 1) :
    spin q = A := by
  apply entries_injective 3
  rw [spin_entries]
  apply recover_injective
  ext i j
  rw [recover_quaternion hq,recover_rank_one h hv hq]

theorem spin_surjective (h : Rot A) : ∃ q : W, ‖q‖ = 1 ∧ spin q = A := by
  obtain ⟨v,hv⟩ := pick_nonzero A
  obtain ⟨hm,hq⟩ := normalized_pick hv
  exact ⟨_,hq,spin_pick h hm hq⟩

theorem spin_neg (q : W) : spin (-q) = spin q := by
  apply entries_injective 3
  rw [spin_entries,spin_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternion]

theorem spin_unit_fibre (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    spin v = spin w ↔ v = w ∨ v = -w := by
  constructor
  · intro he
    have h : quaternion v = quaternion w := by rw [← spin_entries,← spin_entries,he]
    have hp (i j : Fin 4) : v i * v j = w i * w j := by
      have e := recover_quaternion hv i j
      rw [h,recover_quaternion hw] at e
      linarith
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hn
      have hz : w = 0 := PiLp.ext hn
      simp [hz] at hw
    have heq : v i ^ 2 = w i ^ 2 := by simpa [pow_two] using hp i i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos|hneg
    · left
      exact PiLp.ext fun j => mul_left_cancel₀ hi (by rw [← hpos,hp,hpos])
    · right
      apply PiLp.ext
      intro j
      apply mul_left_cancel₀ hi
      have hj := hp i j
      rw [hneg] at hj
      change w i * v j = w i * -w j
      linarith
  · rintro (rfl|rfl)
    · rfl
    exact spin_neg _

end SphereQ
end
#print axioms SphereQ.spin_smooth
#print axioms SphereQ.pick_smooth
#print axioms SphereQ.spin_identity
#print axioms SphereQ.spin_injective
#print axioms SphereQ.spin_rotation
#print axioms SphereQ.pick_lines
#print axioms SphereQ.spin_pick
#print axioms SphereQ.spin_unit_fibre
