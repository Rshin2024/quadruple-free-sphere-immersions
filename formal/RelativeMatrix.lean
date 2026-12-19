import RelativeDegree

/-!
# Jacobian of three ordered surface coincidences

The two groups of three equations are differences with the last
surface. Laplace expansion along the first four columns gives exactly
the scalar triple product of the three parametrized normals.
-/

noncomputable section
open MarkedLabels
namespace SphereQ.Relative

def pairing (x y : Pt) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

private def four (u v : ℝ) (a b c d : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,u,v;
     a.1,b.1,c.1,d.1;
     a.2.1,b.2.1,c.2.1,d.2.1;
     a.2.2,b.2.2,c.2.2,d.2.2]

private theorem det_four (u v : ℝ) (a b c d : Pt) :
    (four u v a b c d).det = u * pairing (MarkedLabels.cross a b) d - v * pairing (MarkedLabels.cross a b) c := by
  let M := four u v a b c d
  have e₁ : M.submatrix Fin.succ (2:Fin 4).succAbove =
      !![a.1,b.1,d.1;a.2.1,b.2.1,d.2.1;a.2.2,b.2.2,d.2.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e₂ : M.submatrix Fin.succ (3:Fin 4).succAbove =
      !![a.1,b.1,c.1;a.2.1,b.2.1,c.2.1;a.2.2,b.2.2,c.2.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change M.det = _
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,e₁,e₂]
  change (-1:ℝ)^0 * 0 * _ + (-1:ℝ)^1 * 0 * _ + (-1:ℝ)^2 * u * _ + (-1:ℝ)^3 * v * _ = _
  simp only [mul_zero,zero_mul,zero_add]
  simp [Matrix.det_fin_three,pairing,MarkedLabels.cross]
  ring

private def five (u v w x y z : ℝ) (a b c d : Pt) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![u,0,0,v,w;
     x,0,0,y,z;
     0,a.1,b.1,c.1,d.1;
     0,a.2.1,b.2.1,c.2.1,d.2.1;
     0,a.2.2,b.2.2,c.2.2,d.2.2]

private theorem det_five (u v w x y z : ℝ) (a b c d : Pt) :
    (five u v w x y z a b c d).det =
      u * (y * pairing (MarkedLabels.cross a b) d - z * pairing (MarkedLabels.cross a b) c) -
      x * (v * pairing (MarkedLabels.cross a b) d - w * pairing (MarkedLabels.cross a b) c) := by
  let M := five u v w x y z a b c d
  have e₁ : M.submatrix (0:Fin 5).succAbove Fin.succ = four y z a b c d := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e₂ : M.submatrix (1:Fin 5).succAbove Fin.succ = four v w a b c d := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change M.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_five,e₁,e₂,det_four,det_four]
  change (-1:ℝ)^0 * u * _ + (-1:ℝ)^1 * x * _ + (-1:ℝ)^2 * 0 * _ +
    (-1:ℝ)^3 * 0 * _ + (-1:ℝ)^4 * 0 * _ = _
  ring

def matrix (a b c d e f : Pt) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![a.1,b.1,0,0,-e.1,-f.1;
     a.2.1,b.2.1,0,0,-e.2.1,-f.2.1;
     a.2.2,b.2.2,0,0,-e.2.2,-f.2.2;
     0,0,c.1,d.1,-e.1,-f.1;
     0,0,c.2.1,d.2.1,-e.2.1,-f.2.1;
     0,0,c.2.2,d.2.2,-e.2.2,-f.2.2]

set_option maxHeartbeats 1000000 in
theorem matrix_det (a b c d e f : Pt) :
    (matrix a b c d e f).det =
      (rows (fun _ => 1) ![MarkedLabels.cross a b,MarkedLabels.cross c d,MarkedLabels.cross e f]).det := by
  let M := matrix a b c d e f
  have e₁ : M.submatrix (0:Fin 6).succAbove Fin.succ =
      five b.2.1 (-e.2.1) (-f.2.1) b.2.2 (-e.2.2) (-f.2.2) c d (-e) (-f) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e₂ : M.submatrix (1:Fin 6).succAbove Fin.succ =
      five b.1 (-e.1) (-f.1) b.2.2 (-e.2.2) (-f.2.2) c d (-e) (-f) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e₃ : M.submatrix (2:Fin 6).succAbove Fin.succ =
      five b.1 (-e.1) (-f.1) b.2.1 (-e.2.1) (-f.2.1) c d (-e) (-f) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change M.det = _
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_six,e₁,e₂,e₃,det_five,det_five,det_five]
  change (-1:ℝ)^0 * a.1 * _ + (-1:ℝ)^1 * a.2.1 * _ + (-1:ℝ)^2 * a.2.2 * _ +
    (-1:ℝ)^3 * 0 * _ + (-1:ℝ)^4 * 0 * _ + (-1:ℝ)^5 * 0 * _ = _
  simp only [mul_zero,zero_mul,add_zero]
  simp [rows,Matrix.det_fin_three,pairing,MarkedLabels.cross]
  ring

end SphereQ.Relative
end
