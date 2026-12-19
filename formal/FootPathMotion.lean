import FootPathChart

/-!
# Interpolating the nonlinear germs

The two remainders have zero value and derivative at the origin.
Adding their interpolation to the moving affine frame keeps both the
chosen centres and their nonsingular differentials exactly unchanged.
-/

noncomputable section
namespace SphereQ.Attachments.FeetPath
open Set Filter Function Topology
open Tubes (J Placement)
open scoped ContDiff Manifold

def error (F : P → P) (p : P) := F p - F 0 - fderiv ℝ F 0 p

@[simp] theorem error_zero (F : P → P) : error F 0 = 0 := by simp [error]

theorem error_smooth {F : P → P} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (error F) :=
  (hF.sub contDiff_const).sub (fderiv ℝ F 0).contDiff

theorem error_derivative {F : P → P} (hF : ContDiff ℝ ∞ F) :
    HasFDerivAt (error F) (0 : PlaneMap) 0 := by
  have hd := ((hF.differentiable (by simp) 0).hasFDerivAt.sub_const (F 0)).sub
    (fderiv ℝ F 0).hasFDerivAt
  rw [sub_self] at hd
  exact hd

def time (t : ℝ) := Real.smoothTransition t
theorem time_smooth : ContDiff ℝ ∞ time := Real.smoothTransition.contDiff

def track (F G : P → P) (c : ℝ → P) (M : ℝ → PlaneMap) (t : ℝ) (p : P) :=
  c (time t) + M (time t) p + (1-time t) • error F p + time t • error G p

variable {c : ℝ → P} {M : ℝ → PlaneMap} {F G : P → P}

theorem track_smooth (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hc : ContDiff ℝ ∞ c) (hM : ContDiff ℝ ∞ (fun z : ℝ × P => M z.1 z.2)) :
    ContDiff ℝ ∞ (uncurry (track F G c M)) := by
  have ht : ContDiff ℝ ∞ (fun z : ℝ × P => time z.1) := time_smooth.comp contDiff_fst
  have hm : ContDiff ℝ ∞ (fun z : ℝ × P => M (time z.1) z.2) :=
    hM.comp (f := fun z : ℝ × P => (time z.1,z.2)) (ht.prodMk contDiff_snd)
  have ha := ((hc.comp ht).add hm).add (((contDiff_const (c := (1:ℝ))).sub ht).smul
    ((error_smooth hF).comp contDiff_snd))
  exact ha.add (ht.smul ((error_smooth hG).comp contDiff_snd))

theorem track_derivative (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (c : ℝ → P) (M : ℝ → PlaneMap) (t : ℝ) :
    fderiv ℝ (track F G c M t) 0 = M (time t) := by
  have hd := ((((M (time t)).hasFDerivAt.const_add (c (time t))).add
    ((error_derivative hF).const_smul (1-time t))).add
    ((error_derivative hG).const_smul (time t))).fderiv
  rw [smul_zero,add_zero,smul_zero,add_zero] at hd
  exact hd

theorem track_left (hc : c 0 = F 0) (hm : M 0 = fderiv ℝ F 0) (G : P → P)
    {t : ℝ} (ht : t ≤ 0) : track F G c M t = F := by
  have he : time t = 0 := Real.smoothTransition.zero_of_nonpos ht
  funext p
  simp only [track,he,hc,hm,sub_zero,one_smul,zero_smul,add_zero,error]
  abel

theorem track_right (hc : c 1 = G 0) (hm : M 1 = fderiv ℝ G 0) (F : P → P)
    {t : ℝ} (ht : 1 ≤ t) : track F G c M t = G := by
  have he : time t = 1 := Real.smoothTransition.one_of_one_le ht
  funext p
  simp only [track,he,hc,hm,sub_self,zero_smul,add_zero,one_smul,error]
  abel

abbrev Planar := J → ℝ → P → P

structure Motion (H : Planar) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (uncurry (H i))
  centers : ∀ t, Injective (fun i => H i t 0)
  rank : ∀ i t, Injective (fderiv ℝ (H i t) 0)

theorem make_motion {F G : J → P → P}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hc : Injective (fun i => F i 0)) (hd : Injective (fun i => G i 0))
    (hm : ∀ i, 0 < jac (fderiv ℝ (F i) 0) * jac (fderiv ℝ (G i) 0)) :
    ∃ H : Planar, Motion H ∧ (∀ i t, t ≤ 0 → H i t = F i) ∧
      (∀ i t, 1 ≤ t → H i t = G i) := by
  obtain ⟨c,hs,hi,h₀,h₁⟩ := centers hc hd
  choose M hM hI m₀ m₁ using fun i => matrix_path (hm i)
  refine ⟨fun i => track (F i) (G i) (c i) (M i),
    ⟨fun i => track_smooth (hF i) (hG i) (hs i) (hM i),?_,?_⟩,
    fun i _ => track_left (h₀ i) (m₀ i 0 le_rfl) (G i),
    fun i _ => track_right (h₁ i) (m₁ i 1 le_rfl) (F i)⟩
  · intro t i j he
    apply hi (time t)
    simpa [track] using he
  · intro i t
    rw [track_derivative (hF i) (hG i)]
    exact hI i _

end SphereQ.Attachments.FeetPath
