import MountNormals

/-!
# Coorientation at every participating point

At an actual event the four lifted points lie strictly inside the round
caps. The chart is parametrized by a positive dilation and translation
of the original foot coordinates. In these coordinates the signed
ambient determinant is computed including the reflection used to
choose the side of the old wall.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks MarkedProfile
open TestSpheres (Pt z orientation det)
open SphereQ (S U Map)
open scoped ContDiff

variable {R : ℝ} {p : Plane} {i : Fin 5} {b : Bool}

def poleLinear (b : Bool) (R : ℝ) : Plane × ℝ →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Q => (-R*Q.2,R*orientation b*Q.1 0,R*Q.1 1)
    map_add' := by intro Q V; simp [mul_add]
    map_smul' := by intro a Q; ext <;> simp <;> ring }

def vertex (i : Fin 5) (R : ℝ) : Pt := (H i + R,z i,z i^2)

theorem pole_agree (i : Fin 5) (b : Bool) (hR : rangeR R) :
    arm i b R 1 =ᶠ[𝓝 0] fun p => vertex i R + (poleLinear b R ∘ revolve shell) p := by
  filter_upwards [(strictCap.zero b).ev (by norm_num)] with p hp
  rw [arm,cap_image i b hR hp.2,raw_one]
  let Q := revolve shell p
  change (-z i ^ 3 + R * ((10*1-Q.2)-9)+2000,z i+R*(orientation b*Q.1 0),z i^2+R*Q.1 1) =
    (H i+R + -R*Q.2,z i+R*orientation b*Q.1 0,z i^2+R*Q.1 1)
  simp only [Prod.mk.injEq,H]
  constructor
  · ring
  constructor
  · ring
  trivial

theorem pole_differential (i : Fin 5) (b : Bool) (hR : rangeR R) (v : Plane) :
    fderiv ℝ (arm i b R 1) 0 v = poleLinear b R (v,0) := by
  have hm := (shell_profile.smooth (by norm_num : ‖(0:Plane)‖ ≤ 4)).differentiableAt (by simp)
  have hd := (((poleLinear b R).hasFDerivAt.comp 0 hm.hasFDerivAt).const_add (vertex i R)).fderiv
  rw [(pole_agree i b hR).fderiv_eq,hd,ContinuousLinearMap.comp_apply,shell_profile.pole_deriv]

theorem jac_pole (i : Fin 5) (b : Bool) (hR : rangeR R) : 0 < jacSign i b R 0 := by
  have h0 : revolve shell (0:Plane) = 0 := by simp [revolve,shell_profile.pole]
  have h := (pole_agree i b hR).self_of_nhds
  simp only [Function.comp_apply,h0,map_zero,add_zero] at h
  unfold jacSign
  dsimp only
  rw [h,pole_differential i b hR,pole_differential i b hR]
  change 0 < orientation b * det ((H i+R,z i,z i^2) -
    (-z i^3+2000,z i,z i^2)) (-R*0,R*orientation b*1,R*0) (-R*0,R*orientation b*0,R*1)
  have he : orientation b ^ 2 = 1 := (orient b).sq
  simp only [det,Prod.fst_sub,Prod.snd_sub,H]
  have hp := pow_pos hR.pos 3
  nlinarith only [hp,congrArg (fun y : ℝ => R^3*y) he]

theorem jac_continuous (i : Fin 5) (b : Bool) (R : ℝ) (hp : ‖p‖ ≤ 4) :
    ContinuousAt (jacSign i b R) p := by
  have hs := arm_smooth i b R hp
  have ha := hs.continuousAt
  have hd := hs.continuousAt_fderiv (by simp)
  have h1 := hd.clm_apply (continuousAt_const (y := e₁))
  have h2 := hd.clm_apply (continuousAt_const (y := e₂))
  have hn := ha.sub (continuousAt_const (y := centre i))
  have hdet : Continuous (fun w : Pt × Pt × Pt => det w.1 w.2.1 w.2.2) := by
    unfold det; fun_prop
  exact continuousAt_const.mul (hdet.continuousAt.comp (hn.prodMk (h1.prodMk h2)))

theorem cap_sign (i : Fin 5) (hR : rangeR R) (hp : ‖p‖ < 4) (hc : strictCap b p) :
    0 < jacSign i b R p := by
  let G := fun s : ℝ => jacSign i b R (s • p)
  have hg : ContinuousOn G (Icc 0 1) := by
    intro s hs
    have h : Continuous (fun t : ℝ => t • p) := by fun_prop
    exact ((jac_continuous i b R (hc.radial hp hs).1.le).comp
      (f := fun t : ℝ => t • p) h.continuousAt).continuousWithinAt
  have hz : 0 < G 0 := by simpa [G] using jac_pole i b hR
  by_contra! hn
  have hu : G 1 ≤ 0 := by simpa [G] using hn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one hg ⟨hu,hz.le⟩
  exact cap_nonzero i hR (hc.radial hp hs).1 (hc.radial hp hs).2 he

theorem strict_of_main (i : Fin 5) (b : Bool) (hR : rangeR R) (hp : ‖p‖ < 4)
    (hm : Main (unbox (arm i b R 1 p))) : strictCap b p := by
  have hc : capRegion (raw b 1 p) := by
    by_contra hn
    exact hm.1 (TestSpheres.tube_lower (rear_tube i b hR hp.le hn))
  have ht := cap_relation hp.le hc
  rw [arm,cap_image i b hR hc,unbox_box] at hm
  by_contra hn
  have he : 9 - (raw b 1 p).1 = cut := le_antisymm hc (le_of_not_gt hn)
  have hq : (raw b 1 p).2.1 ^ 2 + (raw b 1 p).2.2 ^ 2 ≤ (1/1000:ℝ)^2 := by
    have hz := congrArg (fun t : ℝ => t^2) he
    unfold unitTip at ht
    linarith [cut_bounds.2.2]
  have hu {a : ℝ} (ha : a^2 ≤ (1/1000:ℝ)^2) : |R*a| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos hR.pos]
    exact (mul_le_mul hR.2 (abs_le_of_sq_le_sq ha (by norm_num))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply hm.1
  apply TestSpheres.tube_lower (i := i)
  simp only [TestSpheres.tube,embed,add_sub_cancel_left]
  exact ⟨hu (by linarith [sq_nonneg (raw b 1 p).2.2]),
    hu (by linarith [sq_nonneg (raw b 1 p).2.1]),by
      linarith [mul_nonpos_of_nonneg_of_nonpos hR.pos.le
        (show (raw b 1 p).1-9 ≤ 0 by linarith [cut_bounds.1]),(TestSpheres.z_pow i).2.1]⟩

end Mount
