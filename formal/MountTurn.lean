import MountCoordinates

/-!
# Half turns and the two independent choices of orientation

The bend is a global ambient chart. It is a half turn on the flat
base, and the identity on the entire upper shaft and tip. It therefore
cancels a reflected transverse parameter at the foot, while preserving
that reflection on the sphere.
-/

noncomputable section
namespace Mount
open Set Filter Topology MarkedDisks
open WallSwitch (Chart vec wall radialSq Sign)
open TestSpheres (Pt orientation)
open scoped ContDiff

def rotate (a : ℝ) (Z : Pt) : Pt :=
  (Real.cos a * Z.1 - Real.sin a * Z.2.1,
   Real.sin a * Z.1 + Real.cos a * Z.2.1,Z.2.2)

theorem rotate_sq (a : ℝ) (Z : Pt) : radialSq (rotate a Z) = radialSq Z := by
  simp only [radialSq,rotate]
  linear_combination (Z.1^2 + Z.2.1^2) * Real.sin_sq_add_cos_sq a

theorem rotate_inv (a : ℝ) (Z : Pt) : rotate (-a) (rotate a Z) = Z := by
  simp only [rotate,Real.cos_neg,Real.sin_neg]
  apply Prod.ext
  · dsimp
    linear_combination Z.1 * Real.sin_sq_add_cos_sq a
  apply Prod.ext
  · dsimp
    linear_combination Z.2.1 * Real.sin_sq_add_cos_sq a
  rfl

def bend (a : ℝ) (Z : Pt) := rotate (a * WallSwitch.fraction (1/5) Z) Z
def turn (b : Bool) := bend (if b then Real.pi else 0)

theorem bend_smooth (a : ℝ) : ContDiff ℝ ∞ (bend a) := by
  have hf := WallSwitch.frac_smooth (1/5)
  unfold bend rotate
  fun_prop

theorem bend_chart (a : ℝ) : Chart (bend a) := by
  apply Chart.of_inverse (r := bend (-a)) (bend_smooth a) (bend_smooth _)
  intro Z
  simp only [bend,WallSwitch.fraction,rotate_sq,neg_mul]
  exact rotate_inv _ Z

theorem turn_chart (b : Bool) : Chart (turn b) := bend_chart _

theorem turn_outer {Z : Pt} (b : Bool) (h : (1/5:ℝ)^2 ≤ radialSq Z) : turn b Z = Z := by
  rw [turn,bend,WallSwitch.fraction,WallSwitch.step_one
    (by norm_num : ((1/5:ℝ)/2)^2 < (1/5:ℝ)^2) h]
  simp [rotate]

theorem turn_high {Z : Pt} (b : Bool) (h : 1 ≤ Z.1) : turn b Z = Z :=
  turn_outer b (by unfold radialSq; nlinarith [sq_nonneg Z.2.1])

theorem turn_inner {Z : Pt} (b : Bool) (h : radialSq Z ≤ (1/10:ℝ)^2) :
    turn b Z = (orientation b * Z.1,orientation b * Z.2.1,Z.2.2) := by
  have hf : WallSwitch.fraction (1/5) Z = 1 := by
    unfold WallSwitch.fraction
    rw [WallSwitch.step_zero (by norm_num) (by linarith)]
    norm_num
  rw [turn,bend,hf]
  cases b <;> simp [rotate,orientation]

theorem turn_preserves (b : Bool) (Z : Pt) : radialSq (turn b Z) = radialSq Z :=
  rotate_sq _ _

theorem turn_last (b : Bool) (Z : Pt) : (turn b Z).2.2 = Z.2.2 := rfl

theorem turn_control (b : Bool) (Z : Pt) :
    turn b Z = Z ∨ (|(turn b Z).1| ≤ 1/5 ∧ |(turn b Z).2.1| ≤ 1/5) := by
  rcases le_total ((1/5:ℝ)^2) (radialSq Z) with h|h
  · exact .inl (turn_outer b h)
  rw [← turn_preserves b Z] at h
  unfold radialSq at h
  exact .inr ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (turn b Z).2.1]) (by norm_num),
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (turn b Z).1]) (by norm_num)⟩

theorem orient (b : Bool) : Sign (orientation b) := TestSpheres.orientation_sign b

def seat (b : Bool) (s : ℝ) (Q : Plane × ℝ) : Pt :=
  (10*s - Q.2,orientation b * Q.1 0,Q.1 1)

theorem seat_smooth (b : Bool) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane × ℝ => seat b z.1 z.2) := by
  have hf (i : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ × Plane × ℝ => z.2.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd.fst
  exact ((contDiff_const.mul contDiff_fst).sub contDiff_snd.snd).prodMk
    ((contDiff_const.mul (hf 0)).prodMk (hf 1))

theorem seat_chart (b : Bool) (s : ℝ) : Chart (seat b s) := by
  apply Chart.of_inverse (r := fun Z : Pt => (vec (orientation b * Z.2.1,Z.2.2),10*s-Z.1))
    ((seat_smooth b).comp (f := fun p => (s,p)) (contDiff_const.prodMk contDiff_id))
  · exact (vec.contDiff.comp ((contDiff_const.mul contDiff_snd.fst).prodMk contDiff_snd.snd)).prodMk
      (contDiff_const.sub contDiff_fst)
  · intro Q
    simp [seat,(orient b).mul]

def shift (i : Fin 5) (Z : Pt) := wall (base i) + Z

theorem shift_chart (i : Fin 5) : Chart (shift i) :=
  Chart.of_inverse (r := fun Z => Z - wall (base i))
    (contDiff_const.add contDiff_id) (contDiff_id.sub contDiff_const)
    (fun _ => add_sub_cancel_left _ _)

theorem shift_unbox (i : Fin 5) (Z : Pt) :
    unbox (shift i Z) = (TestSpheres.z i + Z.2.1,TestSpheres.z i ^ 2 + Z.2.2,Z.1 - 2000) := by
  change (_,_,(0 : ℝ) + Z.1 - 2000) = _
  rw [zero_add]
  rfl

end Mount
