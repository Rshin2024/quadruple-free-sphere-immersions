import MountCrossing

/-!
# Orientation of the physical coordinate change

Use the two positive parameter vectors of the old wall. The third
vector is their ordered cross product. Positivity at the wall propagates
to every point of the ambient diffeomorphism.
-/

noncomputable section
namespace Mount
open Set Filter Topology MarkedDisks
open TestSpheres (Pt det orientation)
open WallSwitch (vec wall dot cross normal nvec)
open SphereQ (S U Map)
open scoped ContDiff

def E₀ : Pt := (1,0,0)
def E₁ : Pt := (0,1,0)
def E₂ : Pt := (0,0,1)
def e₁ := vec (1,0)
def e₂ := vec (0,1)
def volume (A : Pt →L[ℝ] Pt) := det (A E₀) (A E₁) (A E₂)

theorem det_cross (X V W : Pt) : det X V W = dot X (cross V W) := by
  unfold det dot cross
  dsimp
  ring

theorem expansion (A : Pt →L[ℝ] Pt) (V : Pt) :
    A V = V.1 • A E₀ + V.2.1 • A E₁ + V.2.2 • A E₂ := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  simp [E₀,E₁,E₂]

theorem det_map (A : Pt →L[ℝ] Pt) (X V W : Pt) :
    det (A X) (A V) (A W) = volume A * det X V W := by
  rw [expansion A X,expansion A V,expansion A W]
  simp only [volume,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem det_encode {a : ℝ} (e : Bool) (X V W : Pt) :
    det (a • reflect e X) (a • reflect e V) (a • reflect e W) =
      a^3 * orientation e * det X V W := by
  simp only [det,reflect,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem continuous_volume : Continuous volume := by
  unfold volume det
  fun_prop

theorem volume_nonzero (C : WallSwitch.Ambient) (Z : Pt) :
    volume (fderiv ℝ C.toWorld Z) ≠ 0 := by
  let A := fderiv ℝ C.toWorld Z
  let B := fderiv ℝ C.toLocal (C.toWorld Z)
  have hi : ∀ v, B (A v) = v := by
    have he := fderiv_comp Z (C.inverse_smooth.differentiable (by simp) (C.toWorld Z))
      (C.smooth.differentiable (by simp) Z)
    rw [C.left.id,fderiv_id] at he
    exact fun v => DFunLike.congr_fun he.symm v
  intro h
  have he := det_map B (A E₀) (A E₁) (A E₂)
  rw [hi,hi,hi,show det (A E₀) (A E₁) (A E₂) = 0 from h,mul_zero] at he
  norm_num [det,E₀,E₁,E₂] at he

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)

theorem frame_derivative (hf : SphereQ.Imm f) (V : Pt) :
    fderiv ℝ W.C.toWorld 0 V =
      fderiv ℝ (WallSwitch.branch f x) 0 (WallSwitch.transverse V) +
        V.1 • normal (WallSwitch.branch f x) 0 := by
  let F := WallSwitch.branch f x
  have hs : ContDiff ℝ ∞ F := WallSwitch.branch_smooth hf x
  have ha : W.C.toWorld =ᶠ[𝓝 0] (fun Z => WallSwitch.thicken F Z + F 0) := by
    have h0 : WallSwitch.distSq 0 0 < (20*W.L)^2 := by
      simp [WallSwitch.distSq]
      nlinarith [sq_pos_of_pos W.pos]
    filter_upwards [(WallSwitch.dist_cont 0).continuousAt.eventually (gt_mem_nhds h0)] with Z hZ
    rw [W.wall.frame Z hZ.le,WallSwitch.thicken]
    change F (WallSwitch.transverse Z) + Z.1 • normal F 0 = _
    abel
  have hd := (((WallSwitch.thicken_smooth hs).differentiable (by simp) 0).hasFDerivAt).add_const (F 0)
  rw [ha.fderiv_eq,hd.fderiv]
  exact WallSwitch.thicken_deriv hs V

theorem volume_zero (hf : SphereQ.Imm f) : 0 < volume (fderiv ℝ W.C.toWorld 0) := by
  rw [volume,W.frame_derivative hf,W.frame_derivative hf,W.frame_derivative hf,det_cross]
  have he0 : WallSwitch.transverse E₀ = 0 := by
    change vec (0,0) = 0
    exact vec.map_zero
  rw [he0,map_zero,show E₀.1 = 1 from rfl,show E₁.1 = 0 from rfl,show E₂.1 = 0 from rfl,
    one_smul,zero_add,zero_smul,add_zero,add_zero]
  exact WallSwitch.normal_pos (WallSwitch.branch_rank hf x)

theorem volume_positive (hf : SphereQ.Imm f) (Z : Pt) :
    0 < volume (fderiv ℝ W.C.toWorld Z) := by
  have hc : Continuous (fun Y => volume (fderiv ℝ W.C.toWorld Y)) :=
    continuous_volume.comp (W.C.smooth.continuous_fderiv (by simp))
  by_contra! h
  obtain ⟨Y,hy⟩ := intermediate_value_univ Z 0 hc ⟨h,(W.volume_zero hf).le⟩
  exact volume_nonzero W.C Y hy

def linearEncode : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := W.encode
    map_add' := by
      intro X Y
      simp [encode,reflect,mul_add,smul_add]
    map_smul' := by
      intro a X
      ext <;> simp [encode,reflect] <;> ring }

theorem physical_volume (hf : SphereQ.Imm f) (b : Bool) (Z X V U : Pt)
    (hp : 0 < orientation (xor W.side b) * det X V U) :
    let B := fderiv ℝ (W.C.toWorld ∘ W.encode) Z
    0 < orientation b * det (B X) (B V) (B U) := by
  let A := fderiv ℝ W.C.toWorld (W.encode Z)
  have he : fderiv ℝ (W.C.toWorld ∘ W.encode) Z = A.comp W.linearEncode := by
    exact ((W.C.smooth.differentiable (by simp) (W.encode Z)).hasFDerivAt.comp Z
      W.linearEncode.hasFDerivAt).fderiv
  rw [he]
  change 0 < orientation b * det (A (W.scale • reflect W.side X))
    (A (W.scale • reflect W.side V)) (A (W.scale • reflect W.side U))
  rw [det_map,det_encode]
  have hb : orientation b * orientation W.side = orientation (xor W.side b) := by
    cases b <;> cases W.side <;> norm_num [orientation]
  have hv : 0 < volume A := W.volume_positive hf _
  rw [← hb] at hp
  calc
    0 < (volume A * W.scale^3) * (orientation b * orientation W.side * det X V U) :=
      mul_pos (mul_pos hv (pow_pos W.scale_pos 3)) hp
    _ = _ := by ring

end Window
end Mount
