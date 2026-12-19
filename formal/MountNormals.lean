import MountFrame

/-!
# The source cross product on the full spherical cap

It has the prescribed sign at the pole by direct differentiation. It
cannot become perpendicular to the radial vector elsewhere on the cap,
since the two disk derivatives span its tangent plane. We propagate
the sign by continuity along actual radial paths of the source disk.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks MarkedProfile
open TestSpheres (Pt z orientation det)
open WallSwitch (vec dot cross normal nvec)
open scoped ContDiff

variable {R : ℝ} {p : Plane} {i : Fin 5} {b : Bool}

def strictCap (b : Bool) (p : Plane) := 9 - (raw b 1 p).1 < cut
def centre (i : Fin 5) := box (TestSpheres.center (z i))
def jacSign (i : Fin 5) (b : Bool) (R : ℝ) (p : Plane) :=
  let A := fderiv ℝ (arm i b R 1) p
  orientation b * det (arm i b R 1 p - centre i) (A e₁) (A e₂)

theorem arm_smooth (i : Fin 5) (b : Bool) (R : ℝ) (hp : ‖p‖ ≤ 4) :
    ContDiffAt ℝ ∞ (arm i b R 1) p :=
  (arm_joint i b R 1 hp).comp p (f := fun u => (R,1,u))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem strictCap.ev (hp : ‖p‖ < 4) (hc : strictCap b p) :
    ∀ᶠ q in 𝓝 p, ‖q‖ ≤ 4 ∧ capRegion (raw b 1 q) := by
  have hr : ContinuousAt (raw b 1) p :=
    (seat_chart b 1).smooth.continuous.continuousAt.comp
      ((rod_profile (s := 1) (by norm_num)).smooth hp.le).continuousAt
  have ht : ContinuousAt (fun q => 9 - (raw b 1 q).1) p := continuousAt_const.sub hr.fst
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp,
    ht.eventually_lt continuousAt_const hc] with q hq hh
  exact ⟨hq.le,hh.le⟩

theorem strictCap.zero (b : Bool) : strictCap b 0 := by
  rw [strictCap,raw_axial,norm_zero,shell_profile.pole]
  linarith [cut_bounds.1]

theorem strictCap.radial (hp : ‖p‖ < 4) (hc : strictCap b p) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : ‖s • p‖ < 4 ∧ strictCap b (s • p) := by
  have hn : ‖s • p‖ ≤ ‖p‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hm := shell_profile.monotone ⟨norm_nonneg _,hn.trans hp.le⟩ ⟨norm_nonneg _,hp.le⟩ hn
  rw [strictCap,raw_axial] at hc
  refine ⟨hn.trans_lt hp,?_⟩
  rw [strictCap,raw_axial]
  linarith

theorem cap_sphere (i : Fin 5) (hR : rangeR R) (hp : ‖p‖ ≤ 4)
    (hc : capRegion (raw b 1 p)) :
    TestSpheres.sq (arm i b R 1 p - centre i) = R^2 := by
  have ht := cap_relation hp hc
  unfold unitTip at ht
  have he := embed_radius i R (raw b 1 p)
  rw [ht,mul_one] at he
  rw [arm,cap_image i b hR hc,centre]
  simp only [TestSpheres.sq,Prod.fst_sub,Prod.snd_sub,box] at he ⊢
  linarith

theorem radial_orthogonal {F : Plane → Pt} {Y : Pt} (hf : ContDiffAt ℝ ∞ F p)
    (hs : ∀ᶠ q in 𝓝 p, TestSpheres.sq (F q - Y) = R^2) (v : Plane) :
    TestSpheres.dot (fderiv ℝ F p v) (F p - Y) = 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at hd
  have h := (((hf.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd
    (by simp)).sub_const Y
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h
  have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h
  have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h23
  have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h23
  have hq := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  have he : (fun t : ℝ => TestSpheres.sq (F (p + t • v) - Y)) =ᶠ[𝓝 0] fun _ => R^2 := by
    have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
      simpa using hd.continuousAt.tendsto
    exact ht.eventually hs
  have hz := he.deriv_eq
  rw [deriv_const'] at hz
  have hd' := hq.deriv
  change deriv (fun t : ℝ => TestSpheres.sq (F (p + t • v) - Y)) 0 = _ at hd'
  rw [hz] at hd'
  simp [Function.comp_apply] at hd'
  simp only [TestSpheres.dot,Prod.fst_sub,Prod.snd_sub]
  linarith only [hd']

theorem cap_nonzero (i : Fin 5) (hR : rangeR R) (hp : ‖p‖ < 4) (hc : strictCap b p) :
    jacSign i b R p ≠ 0 := by
  let A := fderiv ℝ (arm i b R 1) p
  let N := arm i b R 1 p - centre i
  have hi : Function.Injective A := arm_rank i b hR (by norm_num) hp.le
  have hs : ∀ᶠ q in 𝓝 p, TestSpheres.sq (arm i b R 1 q - centre i) = R^2 :=
    (hc.ev hp).mono fun _ h => cap_sphere i hR h.1 h.2
  have ht (v : Plane) : TestSpheres.dot (A v) N = 0 :=
    radial_orthogonal (arm_smooth i b R hp.le) hs v
  have hdet : det (A e₁) (A e₂) (nvec A) ≠ 0 := by
    have he : det (A e₁) (A e₂) (nvec A) = dot (nvec A) (nvec A) := by
      simp only [det,nvec,dot,cross,e₁,e₂]
      ring
    rw [he]
    exact (WallSwitch.normal_pos hi).ne'
  apply mul_ne_zero (TestSpheres.orientation_sign b).ne
  intro he
  change det N (A e₁) (A e₂) = 0 at he
  rw [det_cross] at he
  have hn : TestSpheres.dot (nvec A) N = 0 := by
    change dot N (nvec A) = 0 at he
    simp only [dot,TestSpheres.dot] at he ⊢
    linarith
  have hz := TestSpheres.det_kernel hdet (ht e₁) (ht e₂) hn
  have h0 : TestSpheres.sq N = R^2 := hs.self_of_nhds
  rw [hz] at h0
  simp [TestSpheres.sq] at h0
  exact (sq_pos_of_pos hR.pos).ne h0

end Mount
