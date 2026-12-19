import SwitchMovie

/-!
# Support, stationary tails and source collars of the switch
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)

variable {L η s τ t : ℝ} {p : Plane} {k : Signs} {i : Fin 3}
variable (D : Family L)

theorem axial_small (hs : Stage L s τ) (h : axial D s τ p ≠ wall p) :
    distSq 0 (axial D s τ p) < (4*L)^2 := by
  obtain ⟨e,u,he,hu,rfl⟩ := hs
  have hn : D.patch u τ 0 (p+center u) ≠ original 0 (p+center u) := by
    intro heq
    apply h
    rw [axial_rep D hu,heq]
    change _ = (0,p 0,p 1)
    simp [recenter,original,MarkedDisks.place]
  let X := D.patch u τ 0 (p+center u)
  have hX : X.1^2 + X.2.1^2 + X.2.2^2 < (2*L)^2 := (D.support hu _ _ hn).2
  rw [axial_rep D hu]
  change (e*X.1-0)^2 + (X.2.1-u)^2 + (X.2.2-u)^2 < _
  rw [sub_zero,mul_pow,he.sq,one_mul]
  have hu' := (sq_le_sq₀ hu.height.1 D.positive.le).mpr hu.height.2
  linarith only [hX,hu',sq_nonneg X.1,sq_nonneg (X.2.1+u),sq_nonneg (X.2.2+u),
    sq_pos_of_pos D.positive]

theorem joined_outer (η : ℝ) (k : Signs) (hs : Stage L s τ) (hp : 8*L ≤ ‖p‖) :
    joined D η k s τ p = wall p := by
  rw [joined_wall D η k s τ (tag_far D.positive hp),axial_fixed D hs (by linarith [D.positive])]

theorem outer (η : ℝ) (k : Signs) (t : ℝ) (hp : 8*L ≤ ‖p‖) :
    movie D η k t p = wall p :=
  joined_outer D η k (clock D.positive t) hp

theorem support (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (h : joined D η k s τ p ≠ wall p) :
    ‖p‖ < 8*L ∧ distSq 0 (joined D η k s τ p) < (12*L)^2 := by
  refine ⟨lt_of_not_ge (fun hp => h (joined_outer D η k hs hp)),?_⟩
  cases e : labelAt L p using Fin.cases with
  | zero =>
    rw [joined_wall D η k s τ e] at h ⊢
    nlinarith [axial_small D hs h]
  | succ i =>
    rw [joined_finger D η k s τ e]
    exact finger_bound D.positive he (hk i) hs.bound i ((label_finger D.positive).mp e).le

theorem collar (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (i : Fin 3)
    (hp : ‖p‖ ∈ Icc (3*L/20) (rim L)) :
    joined D η k s τ (site L i p) = wall (site L i p) := by
  have hn : ‖locate L i (site L i p)‖ ≤ rim L := by rw [locate_site]; exact hp.2
  have ha : ∀ j, 3*L/20 ≤ ‖locate L j (site L i p)‖ := by
    intro j
    rcases le_total (rim L) ‖locate L j (site L i p)‖ with h|h
    · exact (show 3*L/20 ≤ rim L by unfold rim; linarith [D.positive]).trans h
    rw [unique_site D.positive h hn,locate_site]
    exact hp.1
  rw [joined_near D he hk hs ha,axial_fixed D hs (by linarith [D.positive,(site_bounds D.positive hn).1])]

theorem disk_map (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (i : Fin 3)
    (hp : ‖p‖ ≤ rim L) :
    joined D η k s τ (site L i p) = finger L η (k i) i s p := by
  rcases hp.lt_or_eq with h|h
  · exact joined_site D η k s τ i h
  have h1 : 3*L/20 ≤ ‖p‖ := by rw [h,rim]; linarith [D.positive]
  rw [collar D he hk hs i ⟨h1,hp⟩,finger_collar D.positive he (hk i) i s hp h1]

theorem middle_graph (η : ℝ) (k : Signs) (ht : t ∈ Icc (-1:ℝ) 2) (hp : ‖p‖ < 6*L) :
    movie D η k t p = (height L t * D.ψ (‖p‖^2/(L/10)^2),p 0,p 1) := by
  rw [movie,clock_graph ht,joined_wall D η k _ _ (tag_zero D.positive hp),axial_graph]

theorem flat_time (η : ℝ) (k : Signs) :
    ∃ t ∈ Icc (0:ℝ) 1, height L t = 0 ∧ ∀ p, ‖p‖ < 6*L → movie D η k t p = wall p := by
  obtain ⟨t,ht,h0,_⟩ := passes_zero L
  refine ⟨t,ht,h0,fun p hp => ?_⟩
  rw [middle_graph D η k ⟨by linarith [ht.1],by linarith [ht.2]⟩ hp,h0,zero_mul]
  rfl

theorem start_map (η : ℝ) (k : Signs) (ht : t ≤ -2) :
    movie D η k t = joined D η k L 1 := by
  rw [movie,(clock_start L ht).1,(clock_start L ht).2]

theorem end_map (η : ℝ) (k : Signs) (ht : 3 ≤ t) :
    movie D η k t = joined D η k (-L) 1 := by
  rw [movie,(clock_end L ht).1,(clock_end L ht).2]

theorem local_pole (η : ℝ) (k : Signs) (s τ : ℝ) :
    joined D η k s τ =ᶠ[𝓝 0] axial D s τ := by
  have hh : ‖(0:Plane)‖ < 6*L := by rw [norm_zero]; linarith [D.positive]
  filter_upwards [(continuous_norm.continuousAt (x:=(0:Plane))).eventually
    (gt_mem_nhds hh)] with q hq
  exact joined_wall D η k s τ (tag_zero D.positive hq)

theorem local_foot (η : ℝ) (k : Signs) (s τ : ℝ) (i : Fin 3) :
    joined D η k s τ ∘ site L i =ᶠ[𝓝 0] finger L η (k i) i s := by
  have hh : ‖(0:Plane)‖ < rim L := by rw [norm_zero]; exact rim_pos D.positive
  filter_upwards [(continuous_norm.continuousAt (x:=(0:Plane))).eventually
    (gt_mem_nhds hh)] with q hq
  exact joined_site D η k s τ i hq

end WallSwitch
end
