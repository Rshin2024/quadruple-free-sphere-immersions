import SwitchWall
import SwitchOutside

/-!
# Pasting the wall switch into an immersed sphere

The old map remains literally unchanged outside the active wall patch.
The local coordinate of a source point inside the cut is recovered by
projecting its old image in the straightening chart.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch

open SphereQ (S U Map Imm Good param ctr)
open ChartMovie (widthOK)
open scoped Manifold
variable {L η t : ℝ} {x y : S} {f : Map} {C : Ambient} {u : U} {X : Pt}
    {p : Plane} {k : Signs}

def coords (f : Map) (C : Ambient) (y : S) := C.toLocal (f y)
def code (f : Map) (C : Ambient) (y : S) := transverse (coords f C y)

def graft (f : Map) (C : Ambient) (L : ℝ) (F : Plane → Pt) : Map := fun y =>
  if distSq 0 (coords f C y) < (16*L)^2 then C.toWorld (F (code f C y)) else f y

def sphereMovie (f : Map) (C : Ambient) (D : Family L) (η : ℝ) (k : Signs) :
    SphereQ.Movie := fun t => graft f C L (movie D η k t)

theorem wall_sq (p : Plane) : distSq 0 (wall p) = ‖p‖^2 := by
  change distSq 0 (0,p 0,p 1) = _
  simp [distSq,plane_norm]

theorem Wall.exact (H : Wall f x u C L) (hy : distSq 0 (coords f C y) ≤ (20*L)^2) :
    coords f C y = wall (code f C y) ∧ y = patch x (code f C y) := by
  have h := H.unique _ hy y (C.right (f y)).symm
  exact ⟨(wall_transverse _ h.1).symm,h.2⟩

theorem Wall.chart (H : Wall f x u C L) (hp : ‖p‖ ≤ 20*L) :
    f (patch x p) = C.toWorld (wall p) := by
  have h : distSq 0 (wall p) ≤ (20*L)^2 := by
    rw [wall_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith [H.positive])).mpr hp
  rw [H.frame _ h,transverse_wall,show (wall p).1 = 0 from rfl,zero_smul,add_zero]

theorem Wall.graft_chart (H : Wall f x u C L) (F : Plane → Pt) (hp : ‖p‖ ≤ 12*L) :
    graft f C L F (patch x p) = C.toWorld (F p) := by
  have hc : coords f C (patch x p) = wall p := by
    rw [coords,H.chart (by linarith [H.positive]),C.left]
  have h : distSq 0 (coords f C (patch x p)) < (16*L)^2 := by
    rw [hc,wall_sq]
    exact (sq_lt_sq₀ (norm_nonneg _) (by linarith [H.positive])).mpr (by linarith [H.positive])
  rw [graft,if_pos h,code,hc,transverse_wall]

theorem Wall.old (H : Wall f x u C L) (hy : distSq 0 (coords f C y) ≤ (20*L)^2) :
    f y = C.toWorld (wall (code f C y)) := by
  rw [← (H.exact hy).1,coords,C.right]

variable (D : Family L)

theorem Wall.outside (H : Wall f x u C L) (η : ℝ) (k : Signs) (t : ℝ)
    (hy : (8*L)^2 ≤ distSq 0 (coords f C y)) : sphereMovie f C D η k t y = f y := by
  rw [sphereMovie,graft]
  split
  · rename_i h
    have h' : distSq 0 (coords f C y) ≤ (20*L)^2 := by nlinarith
    rw [(H.exact h').1,wall_sq] at hy
    rw [outer D η k t ((sq_le_sq₀ (by linarith [H.positive]) (norm_nonneg _)).mp hy)]
    exact (H.old h').symm
  rfl

theorem Wall.changed (H : Wall f x u C L) (he : widthOK L η) (hk : Good k)
    (h : sphereMovie f C D η k t y ≠ f y) :
    distSq 0 (coords f C y) < (8*L)^2 ∧
    distSq 0 (C.toLocal (sphereMovie f C D η k t y)) < (12*L)^2 := by
  have hy : distSq 0 (coords f C y) < (8*L)^2 :=
    lt_of_not_ge (fun h' => h (H.outside D η k t h'))
  have hc : distSq 0 (coords f C y) < (16*L)^2 := by nlinarith
  have hn : movie D η k t (code f C y) ≠ wall (code f C y) := by
    intro heq
    apply h
    rw [sphereMovie,graft,if_pos hc,heq]
    exact (H.old (by nlinarith)).symm
  refine ⟨hy,?_⟩
  rw [sphereMovie,graft,if_pos hc,C.left]
  exact (support D he hk (clock H.positive t) hn).2

theorem Wall.fiber (H : Wall f x u C L) (η : ℝ) (k : Signs) (t : ℝ)
    (hx : distSq 0 X ≤ (12*L)^2) (hy : sphereMovie f C D η k t y = C.toWorld X) :
    y = patch x (code f C y) ∧ movie D η k t (code f C y) = X := by
  rw [sphereMovie,graft] at hy
  split at hy
  · rename_i h
    exact ⟨(H.exact (by nlinarith : distSq 0 (coords f C y) ≤ (20*L)^2)).2,C.forward.inj hy⟩
  rename_i h
  have h' : coords f C y = X := by rw [coords,hy,C.left]
  rw [h'] at h
  exfalso
  exact h (by nlinarith [sq_pos_of_pos H.positive])

theorem Wall.free (H : Wall f x u C L) (he : widthOK L η) (hk : Good k)
    (hf : SphereQ.Free f) (t : ℝ) : SphereQ.Free (sphereMovie f C D η k t) := by
  rintro Y pts ⟨hi,hh⟩
  by_cases h : ∀ j, sphereMovie f C D η k t (pts j) = f (pts j)
  · exact hf Y pts ⟨hi,fun j => (h j).symm.trans (hh j)⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hq := (H.changed D he hk hj).2
  rw [hh j] at hq
  have ha (i : Fin 4) := H.fiber D η k t hq.le ((hh i).trans (C.right Y).symm)
  apply avoids D he hk t (code f C ∘ pts) _ (C.toLocal Y) (fun i => (ha i).2)
  intro i j hij
  apply hi
  exact (ha i).1.trans ((congrArg (patch x) hij).trans (ha j).1.symm)

theorem Wall.new_inside (H : Wall f x u C L) (he : widthOK L η) (hk : Good k)
    (hf : ∀ y, f y ∈ u) (t : ℝ) (y : S) : sphereMovie f C D η k t y ∈ u := by
  by_cases h : sphereMovie f C D η k t y = f y
  · rw [h]; exact hf y
  have hq := (H.changed D he hk h).2
  have hg := H.inside (C.toLocal (sphereMovie f C D η k t y)) (by nlinarith)
  rwa [C.right] at hg

end WallSwitch
end
