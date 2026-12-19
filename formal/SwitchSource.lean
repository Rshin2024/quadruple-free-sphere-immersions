import SwitchFinger

/-!
# The three return disks in a single copy of the plane

Every point has one label, including the common seams. Label zero is
the ground sheet and the three successors are the inserted fingers.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


variable {i j : Fin 3} {L : ℝ} {p : Plane}

theorem foot_norm (hL : 0 < L) (i : Fin 3) : ‖site L i 0‖ = 7*L := by
  rw [site,add_zero,turn_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp [plane_norm]

theorem foot_angle (h : i ≠ j) : a i*a j + b i*b j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> simp [a,b] at h ⊢

theorem foot_separate (L : ℝ) (h : i ≠ j) :
    7*L ≤ ‖site L i 0 - site L j 0‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h₁ : (7*L)^2 ≤ (7*L)^2 * (2 - 2*(a i*a j + b i*b j)) := by
    have h₂ : 1 ≤ 2 - 2*(a i*a j + b i*b j) := by linarith [foot_angle h]
    simpa using mul_le_mul_of_nonneg_left h₂ (sq_nonneg (7*L))
  apply h₁.trans
  apply le_of_eq
  simp [site,plane_norm]
  linear_combination -(7*L)^2 * unit i - (7*L)^2 * unit j

theorem locate_norm (L : ℝ) (i : Fin 3) (p : Plane) :
    ‖locate L i p‖ = ‖p - site L i 0‖ := by
  rw [← turn_norm i (locate L i p),locate,map_sub,turn_back,site,add_zero]

theorem site_bounds (hL : 0 < L) (h : ‖locate L i p‖ ≤ rim L) :
    6*L ≤ ‖p‖ ∧ ‖p‖ ≤ 8*L := by
  have ht := abs_le.mp (abs_norm_sub_norm_le p (site L i 0))
  rw [locate_norm,rim] at h
  rw [foot_norm hL] at ht
  constructor <;> linarith [ht.1,ht.2]

theorem unique_site (hL : 0 < L) (hi : ‖locate L i p‖ ≤ rim L)
    (hj : ‖locate L j p‖ ≤ rim L) : i = j := by
  by_contra h
  have hn := norm_sub_le (site L i 0 - p) (site L j 0 - p)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (site L i 0) p,norm_sub_rev (site L j 0) p] at hn
  rw [locate_norm,rim] at hi hj
  linarith [foot_separate L h]

theorem foot_distinct (hL : 0 < L) : Function.Injective (fun i => site L i 0) := by
  intro i j h
  by_contra hn
  have hf := foot_separate L hn
  change site L i 0 = site L j 0 at h
  rw [h,sub_self,norm_zero] at hf
  linarith

def labelAt (L : ℝ) (p : Plane) : Fin 4 := by
  classical
  exact if h : ∃ i, ‖locate L i p‖ < rim L then h.choose.succ else 0

theorem label_finger (hL : 0 < L) :
    labelAt L p = i.succ ↔ ‖locate L i p‖ < rim L := by
  unfold labelAt
  split
  · rename_i h
    rw [Fin.succ_inj]
    exact ⟨fun e => e ▸ h.choose_spec,fun hi => unique_site hL h.choose_spec.le hi.le⟩
  · rename_i h
    exact iff_of_false (Ne.symm (Fin.succ_ne_zero i)) (fun hi => h ⟨i,hi⟩)

theorem label_wall (L : ℝ) (p : Plane) :
    labelAt L p = 0 ↔ ∀ i, rim L ≤ ‖locate L i p‖ := by
  unfold labelAt
  split
  · rename_i h
    exact iff_of_false (Fin.succ_ne_zero h.choose) (fun he => h.choose_spec.not_ge (he _))
  · rename_i h
    push Not at h
    exact iff_of_true rfl h

theorem tag_zero (hL : 0 < L) (hp : ‖p‖ < 6*L) : labelAt L p = 0 := by
  rw [label_wall]
  intro i
  by_contra! hh
  exact hp.not_ge (site_bounds hL hh.le).1

theorem tag_far (hL : 0 < L) (hp : 8*L ≤ ‖p‖) : labelAt L p = 0 := by
  rw [label_wall]
  intro i
  by_contra! hh
  have h := (abs_le.mp (abs_norm_sub_norm_le p (site L i 0))).2
  rw [locate_norm,rim] at hh
  rw [foot_norm hL] at h
  linarith

end WallSwitch
end
