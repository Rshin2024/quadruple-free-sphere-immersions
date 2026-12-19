import EventPlanes

/-!
# Choosing the positive spatial chart

A transposition of two retained labels, together with the same spatial
coordinate transposition, corrects the orientation if needed. Continuity
of the spatial determinant and invertibility at every point propagate
the choice from the central derivative to the whole family.
-/

noncomputable section
open Filter MarkedDisks
open scoped ContDiff Topology
namespace ChartMovie.Crossing

variable {G : World → Levels} {χ ψ : World → Pt} {ε a : Fin 3 → ℝ} {σ : ℝ}

def jacobian (χ : World → Pt) (w : World) : ℝ :=
  (fderiv ℝ (fun x => χ (w.1,x)) w.2).det

def Positive (χ : World → Pt) : Prop := ∀ w, 0 < jacobian χ w

theorem Ambient.jacobian_ne (h : Ambient χ ψ) (w : World) : jacobian χ w ≠ 0 := by
  let A := (fderiv ℝ (fun x => χ (w.1,x)) w.2).toLinearMap
  have hu : IsUnit A := A.isUnit_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr (h.rank _ _))
  exact (LinearMap.isUnit_det A hu).ne_zero

theorem Ambient.jacobian_continuous (h : Ambient χ ψ) : Continuous (jacobian χ) := by
  let j := ContinuousLinearMap.inr ℝ ℝ Pt
  have heq : jacobian χ = fun w => ((fderiv ℝ χ w).comp j).det := by
    funext w
    have hj : HasFDerivAt (fun x => (w.1,x)) j w.2 :=
      (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
    have he := ((h.smooth.differentiable (by simp) w).hasFDerivAt.comp _ hj).fderiv
    exact congrArg ContinuousLinearMap.det he
  rw [heq]
  exact ContinuousLinearMap.continuous_det.comp
    ((h.smooth.continuous_fderiv (by simp)).clm_comp continuous_const)

theorem Ambient.positive (h : Ambient χ ψ) (h0 : 0 < jacobian χ 0) : Positive χ := by
  intro w
  by_contra! hn
  obtain ⟨z,hz⟩ := intermediate_value_univ w 0 h.jacobian_continuous ⟨hn,h0.le⟩
  exact h.jacobian_ne z hz

def swapAxes : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap
    (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap)

theorem swapAxes_involutive (x : Pt) : swapAxes (swapAxes x) = x := rfl

theorem swapAxes_det : swapAxes.det = -1 := by
  rw [ContinuousLinearMap.det,swapAxes,LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_prodMap,LinearMap.det_id,one_mul,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

def perm3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def perm4 : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The designated fourth label stays fixed throughout the reordering. -/
structure Relabel (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm (Fin 4)) : Prop where
  first : ∀ i, q i.castSucc = (p i).castSucc
  last : q 3 = 3

theorem swap_relabel : Relabel perm3 perm4 := by
  constructor
  · intro i
    fin_cases i <;> decide
  · decide

theorem swap_axis (x : Pt) (i : Fin 3) : axis i (swapAxes x) = axis (perm3 i) x := by
  fin_cases i <;> rfl

theorem swap_height (a : Fin 3 → ℝ) (x : Pt) :
    MarkedLabels.height (a ∘ perm3) (swapAxes x) = MarkedLabels.height a x := by
  change a 0*x.1 + a 2*x.2.2 + a 1*x.2.1 = a 0*x.1 + a 1*x.2.1 + a 2*x.2.2
  ring

theorem Ambient.swap (h : Ambient χ ψ) :
    Ambient (swapAxes ∘ χ) (ψ ∘ liftSpace (swapAxes ∘ Prod.snd)) := by
  refine ⟨swapAxes.contDiff.comp h.smooth,
    h.inv_smooth.comp (contDiff_fst.prodMk (swapAxes.contDiff.comp contDiff_snd)),?_,?_⟩
  · exact h.left
  · intro t x
    change swapAxes (χ (t,ψ (t,swapAxes x))) = x
    rw [h.right,swapAxes_involutive]

theorem Ambient.jacobian_swap (h : Ambient χ ψ) (w : World) :
    jacobian (swapAxes ∘ χ) w = -jacobian χ w := by
  have hs : ContDiff ℝ ∞ (fun x => χ (w.1,x)) :=
    h.smooth.comp (f := fun x => (w.1,x)) (contDiff_const.prodMk contDiff_id)
  change (fderiv ℝ (swapAxes ∘ (fun x => χ (w.1,x))) w.2).det = _
  rw [fderiv_comp _ swapAxes.differentiableAt (hs.differentiable (by simp) _),
    swapAxes.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  change swapAxes.det * jacobian χ w = _
  rw [swapAxes_det,neg_one_mul]

theorem NormalForm.swap (h : NormalForm G χ ε a σ) (ha : Ambient χ ψ) :
    NormalForm (fun w => G w ∘ perm4) (swapAxes ∘ χ) (ε ∘ perm3) (a ∘ perm3) σ := by
  have h₀ : swapAxes (χ 0) = 0 := by rw [h.zero,map_zero]
  refine ⟨fun i => h.signs (perm3 i),h.fourth,h₀,
    Eventually.of_forall fun _ => ha.swap.smooth.contDiffAt,?_,?_⟩
  · let s := (ContinuousLinearMap.id ℝ ℝ).prodMap swapAxes
    have hin : Function.Injective s := Function.LeftInverse.injective (g := ⇑s) (fun _ => rfl)
    have hd : DifferentiableAt ℝ (liftSpace χ) 0 :=
      (contDiffAt_fst.prodMk ha.smooth.contDiffAt).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (s ∘ liftSpace χ) 0)
    rw [fderiv_comp _ s.differentiableAt hd,s.fderiv]
    exact hin.comp h.rank
  · filter_upwards [h.planes] with w hw
    constructor
    · intro i
      simp only [Function.comp_apply,swap_axis,swap_relabel.first]
      exact hw.1 (perm3 i)
    · simp only [Function.comp_apply,swap_height,swap_relabel.last]
      exact hw.2

theorem choose_orientation (h : NormalForm G χ ε a σ) (ha : Ambient χ ψ) :
    ∃ (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm (Fin 4)) (χ' ψ' : World → Pt),
      Relabel p q ∧ NormalForm (fun w => G w ∘ q) χ' (ε ∘ p) (a ∘ p) σ ∧
      Ambient χ' ψ' ∧ Positive χ' := by
  rcases lt_or_gt_of_ne (ha.jacobian_ne 0) with hn|hp
  · exact ⟨perm3,perm4,_,_,swap_relabel,h.swap ha,ha.swap,
      ha.swap.positive (by rw [ha.jacobian_swap]; exact neg_pos.mpr hn)⟩
  · exact ⟨Equiv.refl _,Equiv.refl _,χ,ψ,⟨fun _ => rfl,rfl⟩,h,ha,ha.positive hp⟩

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.choose_orientation
