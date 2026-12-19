import RelativeCycle

/-!
# Both cyclic assignments and their orientations

The direction bit selects the cyclic order or its inverse. The source
coordinate transposition on a retained disk is exactly the correction
needed for the middle chart's reversed transverse coordinates.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks MarkedProfile
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Cycle
open Model (tips tips_regular)

def sense (b : Bool) : ℝ := if b then -1 else 1
def label (b : Bool) (i : Fin 3) := if b then i+2 else i+1

def swap : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => pairVec (p 1) (p 0)
    map_add' := by intro p q; ext j; fin_cases j <;> rfl
    map_smul' := by intro c p; ext j; fin_cases j <;> rfl }

def source (b : Bool) (i : Fin 3) : Plane →L[ℝ] Plane :=
  if (b = true ∧ i = 0) ∨ (b = false ∧ i = 2) then ContinuousLinearMap.id ℝ Plane else swap

def ambient (b : Bool) (x : Pt) : Pt := if b then (x.2.1,x.2.2,x.1) else perm x

theorem swap_zero (q : Plane) : swap q 0 = q 1 := rfl
theorem swap_one (q : Plane) : swap q 1 = q 0 := rfl

theorem swap_basis : swap (basis 0) = basis 1 ∧ swap (basis 1) = basis 0 := by
  constructor <;> ext j <;> fin_cases j <;> rfl

theorem swap_norm (p : Plane) : ‖swap p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [plane_norm,plane_norm,swap_zero,swap_one,add_comm]

theorem swap_center (L : ℝ) : swap (center L) = center L := by
  ext j; fin_cases j <;> rfl

theorem swap_dist (L : ℝ) (p : Plane) : ‖swap p - center L‖ = ‖p - center L‖ := by
  rw [show swap p - center L = swap (p - center L) by rw [map_sub,swap_center],swap_norm]

theorem source_inverse (b : Bool) (i : Fin 3) (p : Plane) :
    source b i (source b i p) = p := by
  unfold source
  split
  · rfl
  ext j; fin_cases j <;> rfl

theorem source_norm (b : Bool) (i : Fin 3) (p : Plane) : ‖source b i p‖ = ‖p‖ := by
  unfold source
  split
  · rfl
  exact swap_norm p

theorem permutes (b : Bool) (L η : ℝ) (i : Fin 3) (q : Plane) :
    ambient b (tips L η i q) = tips L η (label b i) (source b i q) := by
  rw [tips,tips,disk_place,disk_place]
  cases b <;> fin_cases i <;>
    simp [ambient,perm,label,source,place,revolve,swap_dist,swap_zero,swap_one]

theorem cyclic_germ {L : ℝ} (hL : 0 < L) (b : Bool) {x : Pt} (hx : inside L x) :
    move L (sense b) =ᶠ[𝓝 x] ambient b := by
  cases b
  · exact move_germ hL hx
  have hc : Continuous (fun y => normSq (y - pole L)) := by unfold normSq; fun_prop
  have hh : normSq (x - pole L) < (3*L/8)^2 :=
    lt_of_le_of_lt hx (by linarith [sq_pos_of_pos hL])
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hh)] with y hy
  have hr : normSq (ambient true y - pole L) = normSq (y - pole L) := by
    simp [ambient,normSq,pole]
    ring
  have hm : move L 1 (ambient true y) = y := move_inner hL (hr.trans_le hy.le)
  exact (congrArg (move L (-1)) hm.symm).trans (move_inverse L 1 (ambient true y))

def assigned (L η : ℝ) (b : Bool) (i : Fin 3) := move L (sense b) ∘ tips L η i

variable {L η : ℝ} {p : Plane} {i : Fin 3}

theorem assigned_germ (hL : 0 < L) (he : widthOK L η) (b : Bool)
    (hx : inside L (tips L η i p)) :
    assigned L η b i =ᶠ[𝓝 p] tips L η (label b i) ∘ source b i := by
  filter_upwards [((tips_regular hL he i).1.continuous.tendsto p).eventually
    (cyclic_germ hL b hx)] with q hq
  exact hq.trans (permutes b L η i q)

theorem oriented (b : Bool) (i : Fin 3) (A : Plane →L[ℝ] Pt) :
    orient i (A (source b i (basis 0))) (A (source b i (basis 1))) =
      orient (label b i) (A (basis 0)) (A (basis 1)) := by
  cases b <;> fin_cases i <;>
    simp [label,source,orient,swap_basis.1,swap_basis.2]

theorem assigned_normal (hL : 0 < L) (he : widthOK L η) (b : Bool)
    (hx : inside L (tips L η i p)) :
    normal (assigned L η b) i p =
      normal (tips L η) (label b i) (source b i p) := by
  rw [normal,normal,(assigned_germ hL he b hx).fderiv_eq,
    fderiv_comp _ ((tips_regular hL he _).1.differentiable (by simp) _)
      (source b i).differentiableAt,(source b i).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,oriented b i]

theorem assigned_images (hL : 0 < L) (he : widthOK L η) (b : Bool)
    (i : Fin 3) {x : Pt} (hx : inside L x) :
    x ∈ assigned L η b i '' footprint (60*L) 0 ↔
      x ∈ tips L η (label b i) '' footprint (60*L) 0 := by
  have hd (q : Plane) : source b i q ∈ footprint (60*L) 0 ↔ q ∈ footprint (60*L) 0 := by
    simp [footprint,source_norm]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [inside,assigned,comp_apply,move_radius] at hx
    exact ⟨_,(hd q).mpr hq,(assigned_germ hL he b hx).self_of_nhds.symm⟩
  rintro ⟨q,hq,rfl⟩
  have hm := permutes b L η i (source b i q)
  rw [source_inverse] at hm
  have hr (y : Pt) : normSq (ambient b y - pole L) = normSq (y - pole L) := by
    cases b <;> simp [ambient,perm,normSq,pole] <;> ring
  rw [← hm,inside,hr] at hx
  exact ⟨source b i q,(hd _).mpr hq,
    (cyclic_germ hL b hx).self_of_nhds.trans hm⟩

end SphereQ.Relative.Cycle
end
