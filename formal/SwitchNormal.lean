import SwitchSigns
import EventExtension

/-!
# Straightening a single regular wall

A transverse coordinate obtained from the cross product makes the
thickening nonsingular. Extend this germ to an ambient diffeomorphism.
Its restriction to the central axis is the oriented normal line on a
neighborhood of the given point.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie.Crossing (Smooth0 derivative_equiv extension)

variable {F : Plane → Pt} {A : Plane →L[ℝ] Pt}

def dot (X Y : Pt) := X.1*Y.1+X.2.1*Y.2.1+X.2.2*Y.2.2

def nvec (A : Plane →L[ℝ] Pt) := cross (A (vec (1,0))) (A (vec (0,1)))

theorem expansion (A : Plane →L[ℝ] Pt) (p : Plane) :
    A p = p 0 • A (vec (1,0)) + p 1 • A (vec (0,1)) := by
  rw [← map_smul A,← map_smul A,← map_add]
  congr 1
  ext j
  fin_cases j <;> simp

theorem normal_perp (A : Plane →L[ℝ] Pt) (p : Plane) : dot (nvec A) (A p) = 0 := by
  rw [expansion]
  simp [nvec,cross,dot]
  ring

theorem normal_ne (hA : Function.Injective A) : nvec A ≠ 0 := by
  intro hn
  let U := A (vec (1,0))
  let V := A (vec (0,1))
  have h1 : U.2.1*V.2.2-U.2.2*V.2.1 = 0 := congrArg Prod.fst hn
  have h2 : U.2.2*V.1-U.1*V.2.2 = 0 := congrArg (fun X : Pt => X.2.1) hn
  have h3 : U.1*V.2.1-U.2.1*V.1 = 0 := congrArg (fun X : Pt => X.2.2) hn
  have h (u v : ℝ) (hv : v • U - u • V = 0) : u = 0 := by
    have hp : vec (v,-u) = 0 := by
      apply hA
      rw [expansion A (vec (v,-u)),vec_zero,vec_one,neg_smul,← sub_eq_add_neg,map_zero]
      exact hv
    have hh : -u = 0 := congrArg (fun p : Plane => p 1) hp
    exact neg_eq_zero.mp hh
  have hx : U = 0 := by
    apply Prod.ext
    · apply h U.1 V.1
      ext <;> simp <;> linarith
    apply Prod.ext
    · apply h U.2.1 V.2.1
      ext <;> simp <;> linarith
    · apply h U.2.2 V.2.2
      ext <;> simp <;> linarith
  have hh := hA (hx.trans (map_zero A).symm)
  have hbad : (1:ℝ) = 0 := congrArg (fun p : Plane => p 0) hh
  exact one_ne_zero hbad

theorem normal_pos (hA : Function.Injective A) : 0 < dot (nvec A) (nvec A) := by
  let N := nvec A
  by_contra! hh
  change N.1*N.1 + N.2.1*N.2.1 + N.2.2*N.2.2 ≤ 0 at hh
  apply normal_ne hA
  change N = 0
  have h (x : ℝ) (hx : x*x ≤ 0) : x = 0 := by nlinarith
  exact Prod.ext (h _ (by nlinarith [sq_nonneg N.2.1,sq_nonneg N.2.2]))
    (Prod.ext (h _ (by nlinarith [sq_nonneg N.1,sq_nonneg N.2.2]))
      (h _ (by nlinarith [sq_nonneg N.1,sq_nonneg N.2.1])))

def transverse : Pt →L[ℝ] Plane := vec.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem transverse_wall (p : Plane) : transverse (wall p) = p := vec_eta p

theorem wall_transverse (X : Pt) (h : X.1 = 0) : wall (transverse X) = X := by
  exact Prod.ext h.symm rfl

def thicken (F : Plane → Pt) (X : Pt) : Pt :=
  F (transverse X) - F 0 + X.1 • normal F 0

theorem thicken_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (thicken F) :=
  ((hF.comp transverse.contDiff).sub contDiff_const).add (contDiff_fst.smul contDiff_const)

theorem thicken_deriv (hF : ContDiff ℝ ∞ F) (V : Pt) :
    fderiv ℝ (thicken F) 0 V =
      fderiv ℝ F 0 (transverse V) + V.1 • normal F 0 := by
  have h := ((hF.differentiable (by simp) (transverse 0)).hasFDerivAt.comp 0
    transverse.hasFDerivAt).sub_const (F 0)
  have hd := h.add ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:Pt))).smul_const (normal F 0))
  rw [map_zero] at hd
  exact DFunLike.congr_fun hd.fderiv V

theorem thicken_rank (hF : ContDiff ℝ ∞ F) (hr : Function.Injective (fderiv ℝ F 0)) :
    Function.Injective (fderiv ℝ (thicken F) 0) := by
  let A := fderiv ℝ F 0
  apply (injective_iff_map_eq_zero _).mpr
  intro V h
  rw [thicken_deriv hF] at h
  change A (transverse V) + V.1 • nvec A = 0 at h
  have h1 : V.1 = 0 := by
    have hd := congrArg (dot (nvec A)) h
    have hh : V.1 * dot (nvec A) (nvec A) = 0 := by
      have hl := normal_perp A (transverse V)
      simp [dot] at hd hl
      unfold dot
      linear_combination hd - hl
    exact (mul_eq_zero.mp hh).resolve_right (normal_pos hr).ne'
  rw [h1,zero_smul,add_zero] at h
  have h2 : transverse V = 0 := hr (h.trans (map_zero A).symm)
  rw [← wall_transverse V h1,h2,map_zero]

/-- Rigid spatial coordinates are unnecessary for the global gluing.
Both maps of the ambient chart are jointly smooth and inverse. -/
structure Ambient where
  toWorld : Pt → Pt
  toLocal : Pt → Pt
  smooth : ContDiff ℝ ∞ toWorld
  inverse_smooth : ContDiff ℝ ∞ toLocal
  left : Function.LeftInverse toLocal toWorld
  right : Function.RightInverse toLocal toWorld

theorem Ambient.forward (C : Ambient) : Chart C.toWorld :=
  Chart.of_inverse C.smooth C.inverse_smooth C.left

theorem Ambient.backwards (C : Ambient) : Chart C.toLocal :=
  Chart.of_inverse C.inverse_smooth C.smooth C.right

/-- The first coordinate is the positive normal parameter for the
orientation carried by the chosen parametrization of the wall. -/
def Agrees (C : Ambient) (F : Plane → Pt) : Prop :=
  ∀ᶠ X in 𝓝 (0:Pt), C.toWorld X = F (transverse X) + X.1 • normal F 0

theorem ambient_exists (hF : ContDiff ℝ ∞ F) (hr : Function.Injective (fderiv ℝ F 0)) :
    ∃ C : Ambient, Agrees C F := by
  have hz : thicken F 0 = 0 := by simp [thicken]
  have hs := thicken_smooth hF
  obtain ⟨A,ha⟩ := derivative_equiv hs.contDiffAt (thicken_rank hF hr) rfl
  obtain ⟨G,H,hg,hG,hH,hl,hr',_⟩ :=
    extension (f:=thicken F) (Eventually.of_forall (fun _ => hs.contDiffAt)) hz ha
  let C : Ambient := {
    toWorld := fun X => G X + F 0
    toLocal := fun Y => H (Y-F 0)
    smooth := hG.add contDiff_const
    inverse_smooth := hH.comp (contDiff_id.sub contDiff_const)
    left := fun X => by dsimp only; rw [add_sub_cancel_right,hl]
    right := fun Y => by dsimp only; rw [hr' _,sub_add_cancel] }
  refine ⟨C,?_⟩
  filter_upwards [hg] with X hX
  change G X + F 0 = _
  rw [hX,thicken]
  abel

end WallSwitch
end
