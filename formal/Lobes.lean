import LobesMatched
import LobesCoverage
import LobesAsymmetric
import SphereUpper

/-!
# The two-lobed surface of revolution

The two changes of hemisphere have identical event sets and the middle
spheres are joined by rotations. Their two event chains therefore
cancel, including when each individual count is odd. The final theorem
uses the cancellation theorem and applies to arbitrary overlapping unit
circles with arbitrarily short roundings near their two inner poles.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function

theorem straighten (hc : Cancellation) : Joined univ splitMap smoothMap := by
  obtain ⟨A,B,hA,hB,h0,h1,k0,k1,ht,hu,he⟩ := matched_perturbation
  obtain ⟨x,hx⟩ := At.exists split_good
  obtain ⟨y,hy⟩ := At.exists first_good
  obtain ⟨z,hz⟩ := At.exists smooth_good
  have hy' := hy.transport mixed_join
  have hq := placement_chain hA isOpen_univ (fun _ _ => mem_univ _) zero_le_one ht
    (h0.symm ▸ hx) (h1.symm ▸ hy)
  have hr := placement_chain hB isOpen_univ (fun _ _ => mem_univ _) zero_le_one hu
    (k0.symm ▸ hy') (k1.symm ▸ hz)
  rw [he] at hq
  apply (at_iff hx hz).mpr
  rcases hq.reduce hc with ⟨h,hl⟩|⟨h,hl⟩ <;> rcases hr.reduce hc with ⟨h',hm⟩|⟨h',hm⟩
  · exact hl.trans hm
  · omega
  · omega
  exact hc hl.reverse hm

/-- All parameters in this interval give the same oriented single-loop
meridian type. The resulting class is the inward embedding. -/
theorem family (hc : Cancellation) {a : ℝ} (ha : 0 < a) (hu : a < 1/2) :
    Good univ (lobe a) ∧ doubles (lobe a) = circle a ∧ Joined univ (lobe a) inward := by
  have hh : a < 3/2 := by linarith
  exact ⟨lobe_good ha hh,double_circle ha hu,(split_path ha hh).trans
    ((straighten hc).trans (round_path.trans reflected_inward))⟩

theorem two_lobed (hc : Cancellation) : Joined univ j inward :=
  (family hc (a := 1/4) (by norm_num) (by norm_num)).2.2

theorem j_good : Good univ j := lobe_good (by norm_num) (by norm_num)

theorem j_double : doubles j = circle (1/4) := double_circle (by norm_num) (by norm_num)

theorem j_inward : Joined univ j inward := two_lobed cancellation

/-- Inward classification of the actual circular lobes with the smooth
horizontal bridge. The lemmas right_sphere, left_sphere, bridge and
oriented describe the parametrization and its coorientations. -/
theorem Round.inward_class (R : Round) : Joined univ R.surface inward :=
  R.to_split.trans ((straighten cancellation).trans (round_path.trans reflected_inward))

theorem Round.component_eq (R : Round) :
    component ⟨R.surface,R.good⟩ = component ne :=
  (SphereQ.component_eq _ _).mpr R.inward_class

/-- For every overlap 0 < c < 1 we may retain the exact unit circular
arcs up to arbitrarily small end neighborhoods. The oriented immersed
sphere has a single double circle and joins the inward round sphere
through immersions with at most three preimages per point. -/
theorem seidel {c ε : ℝ} (hc : 0 < c) (hu : c < 1) (hε : 0 < ε) :
    ∃ R : Round, R.c = c ∧ R.Small ε ∧ Good univ R.surface ∧
      doubles R.surface = {Z : Y | Z.1 = 0 ∧ Z.2.1^2 + Z.2.2^2 = 1-c^2} ∧
      Joined univ R.surface inward := by
  obtain ⟨R,he,hs⟩ := Round.fit hc hu hε
  exact ⟨R,he,hs,R.good,by rw [← he]; exact R.one_circle,R.inward_class⟩

/-- The axial extrema need not be symmetric. The derivative signs in
TwoTurns determine the same inward class even if the precise round
profile and its circular pieces are changed. -/
theorem TwoTurns.inward_class {A B : ℝ → ℝ} {l r : ℝ} (h : TwoTurns A B l r) :
    Joined univ (revolve A B) inward :=
  h.to_polynomial.trans (family cancellation (a := 1/3) (by norm_num) (by norm_num)).2.2

end SphereQ.Lobes
end
#print axioms SphereQ.Lobes.TwoTurns.inward_class
#print axioms SphereQ.Lobes.Round.right_image
#print axioms SphereQ.Lobes.Round.left_image
#print axioms SphereQ.Lobes.Round.middle_image
#print axioms SphereQ.Lobes.seidel
#print axioms SphereQ.Lobes.Round.inward_class
#print axioms SphereQ.Lobes.Round.component_eq
#print axioms SphereQ.Lobes.Round.transverse
#print axioms SphereQ.Lobes.Round.oriented
#print axioms SphereQ.Lobes.Round.no_third
#print axioms SphereQ.Lobes.Round.inside_both
#print axioms SphereQ.Lobes.j_inward
#print axioms SphereQ.Lobes.j_good
#print axioms SphereQ.Lobes.j_double
#print axioms SphereQ.Lobes.double_transverse
#print axioms SphereQ.Lobes.outside_lobe
#print axioms SphereQ.Lobes.relative_regular
#print axioms SphereQ.Lobes.matched_perturbation
#print axioms SphereQ.Lobes.family
#print axioms SphereQ.Lobes.two_lobed
