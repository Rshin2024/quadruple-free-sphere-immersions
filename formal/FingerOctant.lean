import FingerPointed
import ConvertCalibrationRay

/-!
# Octants of the original stationary triple

The level functions are taken in the original target. The ordered
three signs use the orientation of the source sphere, including when
a stereographic chart reverses that orientation.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (polar)
open SphereQ.Convert (site eventNormal)
open TestSpheres (orientation)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}

def Data.normal (K : Data u f) (i : Fin 3) :=
  polar (param (K.points i)) 0 • WallSwitch.nvec (fderiv ℝ (f ∘ param (K.points i)) 0)

structure Octant (K : Data u f) (b : Fin 3 → Bool) (g : Fin 3 → Y → ℝ) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (g i) (K.tube 0)
  mark : ∀ i, g i (K.tube 0) = 0
  retained : ∀ i, ∀ᶠ x in 𝓝 (K.points i), g i (f x) = 0
  exact_image : ∀ᶠ X in 𝓝 (K.tube 0), X ∈ range f ↔ ∃ i, g i X = 0
  signs : ∀ i, 0 < orientation (b i) * fderiv ℝ (g i) (K.tube 0) (K.normal i)

def levels (M : EventModel F t (K.tube 0) K.four A ε) (i : Fin 3) (X : Y) :=
  ε i * M.G (0,X - K.tube 0) i.castSucc

def axialSign (K : Data u f) (A : World →L[ℝ] Levels) (i : Fin 3) : ℝ :=
  A (0,K.normal i) i.castSucc

theorem old_patch (hf : ∀ s z, z ∉ K.support → F s z = f z) (i : Fin 3) (t : ℝ) :
    F t =ᶠ[𝓝 (K.points i)] f := by
  have hc : IsCompact K.support :=
    (isCompact_closedBall (0:P) _).image K.smooth_foot.continuous
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (K.retained i)] with x hx
  exact hf _ _ hx

theorem axial_eq (hf : ∀ s z, z ∉ K.support → F s z = f z) (i : Fin 3) (t : ℝ)
    (A : World →L[ℝ] Levels) :
    axialSign K A i =
      A (0,eventNormal F t (K.four i.castSucc)) i.castSucc * polar (param (K.four i.castSucc)) 0 := by
  have ht : Tendsto (param (K.points i)) (𝓝 (0:P)) (𝓝 (K.points i)) :=
    by simpa using (param_smooth (K.points i)).continuous.tendsto (0:P)
  have hh : F t ∘ param (K.points i) =ᶠ[𝓝 (0:P)] f ∘ param (K.points i) :=
    ht.eventually (old_patch hf i t)
  rw [K.first_three,eventNormal,hh.fderiv_eq,axialSign,Data.normal]
  let w := WallSwitch.nvec (fderiv ℝ (f ∘ param (K.points i)) 0)
  let c := polar (param (K.points i)) 0
  have he : ((0:ℝ),c • w) = c • ((0:ℝ),w) := Prod.ext (smul_zero c).symm rfl
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem axial_ne (ho : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (hf : ∀ s z, z ∉ K.support → F s z = f z) (i : Fin 3) :
    axialSign K A i ≠ 0 := by
  rw [axial_eq hf i t A]
  exact mul_ne_zero (Convert.conormal_ne ho.regular ho.event _) (Attachments.polar_ne
    (param_smooth _) (Attachments.param_rank outward_regular _ _))

def DirectionChoice (K : Data u f) (A : World →L[ℝ] Levels) (b : Fin 3 → Bool)
    (ε : Fin 3 → ℝ) := ∀ i, 0 < orientation (b i) * (ε i * axialSign K A i)

theorem choose_direction (ho : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (hf : ∀ s z, z ∉ K.support → F s z = f z) (b : Fin 3 → Bool) :
    ∃ ε, signOK ε ∧ DirectionChoice K A b ε := by
  let c := fun i => orientation (b i) * axialSign K A i
  let e := fun i => if 0 < c i then (1:ℝ) else -1
  refine ⟨e,fun i => by unfold e;split <;> simp,fun i => ?_⟩
  have hn : c i ≠ 0 := mul_ne_zero (by cases b i <;> norm_num [orientation]) (axial_ne ho hf i)
  have he : 0 < e i * c i := by
    unfold e
    split
    · rwa [one_mul]
    rename_i h
    rw [neg_one_mul]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hn)
  rwa [mul_left_comm]

end SphereQ.Finger
end
#print axioms SphereQ.Finger.choose_direction
