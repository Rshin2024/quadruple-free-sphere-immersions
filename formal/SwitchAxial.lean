import SwitchCoordinates

/-!
# The signed graph and the two roundings

Use the same smooth family of rounded disks as the marked-triple
comparison. Translate its source pole to zero, recenter transversely,
and scale its axial component by s/L. At zero the resulting ambient
linear map is singular, but the disk is a graph at that time.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open MarkedRound (step step_smooth step_range)
open ChartMovie (widthOK fine)

variable {L η e h s τ t : ℝ} {p : Plane}

def bundle (hL : 0 < L) (he : widthOK L η) := MarkedRound.family hL (fine he)

/-- The graph moves through s = 0. Any nontrivial rounding is at one
of the two full heights. -/
def Stage (L s τ : ℝ) : Prop :=
  ∃ e h, Sign e ∧ Active L h τ ∧ s = e*h

theorem Stage.bound (hs : Stage L s τ) : |s| ≤ L := by
  obtain ⟨e,h,h₁,h₂,rfl⟩ := hs
  rw [h₁.abs, abs_of_nonneg h₂.height.1]
  exact h₂.height.2

theorem stage_end (hL : 0 < L) (he : Sign e) : Stage L (e*L) 1 :=
  ⟨e,L,he,rounding hL ⟨zero_le_one,le_rfl⟩,rfl⟩

theorem stage_graph (hs : |s| ≤ L) : Stage L s 0 := by
  rcases le_total 0 s with h|h
  · exact ⟨1,s,Or.inr rfl,moving ⟨h,(le_abs_self _).trans hs⟩,(one_mul _).symm⟩
  exact ⟨-1,-s,Or.inl rfl,moving ⟨neg_nonneg.mpr h,by linarith [(abs_le.mp hs).1]⟩,by ring⟩

def height (L t : ℝ) := L*(1-2*step 0 1 t)
def roundTime (t : ℝ) := 1-step (-2) (-1) t + step 2 3 t

theorem height_smooth (L : ℝ) : ContDiff ℝ ∞ (height L) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (step_smooth _ _)))

theorem time_smooth : ContDiff ℝ ∞ roundTime :=
  (contDiff_const.sub (step_smooth _ _)).add (step_smooth _ _)

theorem clock_start (L : ℝ) (ht : t ≤ -2) : height L t = L ∧ roundTime t = 1 := by
  have h1 : step 0 1 t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
  have h2 : step (-2) (-1) t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
  have h3 : step 2 3 t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
  simp [height,roundTime,h1,h2,h3]

theorem clock_end (L : ℝ) (ht : 3 ≤ t) : height L t = -L ∧ roundTime t = 1 := by
  have h1 : step 0 1 t = 1 := Real.smoothTransition.one_of_one_le (by norm_num; linarith)
  have h2 : step (-2) (-1) t = 1 := Real.smoothTransition.one_of_one_le (by norm_num; linarith)
  have h3 : step 2 3 t = 1 := Real.smoothTransition.one_of_one_le (by norm_num; linarith)
  simp [height,roundTime,h1,h2,h3]
  ring

theorem clock_graph (ht : t ∈ Icc (-1 : ℝ) 2) : roundTime t = 0 := by
  have h2 : step (-2) (-1) t = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num; linarith [ht.1])
  have h3 : step 2 3 t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith [ht.2])
  simp [roundTime,h2,h3]

theorem clock (hL : 0 < L) (t : ℝ) : Stage L (height L t) (roundTime t) := by
  rcases le_total t 0 with ht|ht
  · have h1 : step 0 1 t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
    have h3 : step 2 3 t = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
    refine ⟨1,L,Or.inr rfl,rounding hL ?_,by simp [height,h1]⟩
    have h2 := step_range (-2) (-1) t
    rw [roundTime,h3]
    constructor <;> linarith [h2.1,h2.2]
  rcases le_total 1 t with ht'|ht'
  · have h1 : step 0 1 t = 1 := Real.smoothTransition.one_of_one_le (by norm_num; linarith)
    have h2 : step (-2) (-1) t = 1 := Real.smoothTransition.one_of_one_le (by norm_num; linarith)
    refine ⟨-1,L,Or.inl rfl,rounding hL ?_,by simp [height,h1]; ring⟩
    simpa [roundTime,h2] using step_range 2 3 t
  rw [clock_graph ⟨by linarith,by linarith⟩]
  apply stage_graph
  have h := step_range 0 1 t
  rw [height,abs_le]
  constructor <;> nlinarith [h.1,h.2]

theorem passes_zero (L : ℝ) : ∃ t ∈ Icc (0 : ℝ) 1, height L t = 0 ∧ roundTime t = 0 := by
  have h : (1:ℝ)/2 ∈ Icc (step 0 1 0) (step 0 1 1) := by norm_num [step]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (step_smooth 0 1).continuous.continuousOn h
  exact ⟨t,ht,by rw [height,he]; ring,clock_graph ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

def recenter (e h : ℝ) (X : Pt) : Pt := (e*X.1,X.2.1-h,X.2.2-h)

theorem recenter_chart (he : Sign e) (h : ℝ) : Chart (recenter e h) := by
  refine Chart.of_inverse (r := recenter e (-h)) ?_ ?_ ?_
  · unfold recenter; fun_prop
  · unfold recenter; fun_prop
  · intro X
    simp [recenter,he.mul]

theorem translate_chart (p : Plane) : Chart (fun q => q + p) :=
  Chart.of_inverse (r := fun q => q - p) (contDiff_id.add contDiff_const)
    (contDiff_id.sub contDiff_const) (fun _ => add_sub_cancel_right _ _)

def axial (D : Family L) (s τ : ℝ) (p : Plane) : Pt :=
  recenter (s/L) L (D.patch L τ 0 (p+center L))

variable (D : Family L)

theorem axial_graph (s : ℝ) (p : Plane) :
    axial D s 0 p = (s * D.ψ (‖p‖^2 / (L/10)^2),p 0,p 1) := by
  have hL := D.positive.ne'
  simp only [axial,D.graph_formula,add_sub_cancel_right,recenter,MarkedDisks.place]
  simp only [PiLp.add_apply,center_apply,add_sub_cancel_right]
  rw [← mul_assoc,div_mul_cancel₀ _ hL]

theorem axial_rep {e : ℝ} (ha : Active L h τ) (p : Plane) :
    axial D (e*h) τ p = recenter e h (D.patch h τ 0 (p+center h)) := by
  rcases ha.stages with hh|hh
  · rw [hh,axial_graph,D.graph_formula]
    simp [recenter,MarkedDisks.place,mul_assoc]
  · rw [hh,axial,mul_div_cancel_right₀ _ D.positive.ne']

theorem axial_smooth : ContDiff ℝ ∞
    (fun z : ℝ × Plane => axial D (height L z.1) (roundTime z.1) z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Plane => (z.1,z.2 + center L)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have h := (D.joint 0 (S:=fun _ => L) contDiff_const time_smooth).comp hp
  exact ((((height_smooth L).comp contDiff_fst).div_const L).mul h.fst).prodMk
    ((h.snd.fst.sub contDiff_const).prodMk (h.snd.snd.sub contDiff_const))

theorem axial_chart (hs : Stage L s τ) : Chart (axial D s τ) := by
  obtain ⟨e,h,h₁,h₂,rfl⟩ := hs
  have hd : Chart (D.patch h τ 0) :=
    ⟨D.smooth h τ 0,D.patch_injective h₂ 0,D.full_rank h₂ 0⟩
  rw [show axial D (e*h) τ =
      recenter e h ∘ D.patch h τ 0 ∘ (fun p => p+center h) from funext (axial_rep D h₂)]
  exact (recenter_chart h₁ h).comp (hd.comp (translate_chart _))

theorem axial_fixed (hs : Stage L s τ) (hp : 2*(L/10) ≤ ‖p‖) :
    axial D s τ p = wall p := by
  obtain ⟨e,h,h₁,h₂,rfl⟩ := hs
  rw [axial_rep D h₂, D.fixed h₂ 0 (by simpa using hp)]
  change _ = (0,p 0,p 1)
  simp [recenter,original,MarkedDisks.place]

theorem axial_marked (hs : Stage L s τ) :
    axial D s τ 0 = origin s ∧ ∀ v, fderiv ℝ (axial D s τ) 0 v = wall v := by
  obtain ⟨e,h,h₁,h₂,rfl⟩ := hs
  have hd := D.marked h₂ 0
  constructor
  · rw [axial_rep D h₂,zero_add,hd.1]
    simp [recenter,pole,origin]
  intro v
  let A : Pt →L[ℝ] Pt := LinearMap.toContinuousLinearMap {
    toFun := recenter e 0
    map_add' := by intro x y; simp [recenter,mul_add]; rfl
    map_smul' := by intro c x; simp [recenter,mul_left_comm]; rfl }
  have hf : axial D (e*h) τ =
      fun p => A (D.patch h τ 0 (p+center h)) + ((0,-h,-h) : Pt) := by
    funext p
    rw [axial_rep D h₂]
    change _ = recenter e 0 _ + _
    simp [recenter,sub_eq_add_neg]
    rfl
  have ht := (hasFDerivAt_id (𝕜:=ℝ) (0:Plane)).add_const (center h)
  have hm := ((D.smooth h τ 0).differentiable (by simp) (id (0 : Plane) + center h)).hasFDerivAt
  have hg := hm.comp 0 ht
  rw [hf]
  have hj := ((A.hasFDerivAt.comp 0 hg).add_const ((0,-h,-h) : Pt)).fderiv
  simp only [Function.comp_apply,id_eq] at hj
  rw [hj]
  change recenter e 0 (fderiv ℝ (D.patch h τ 0) (0 + center h) v) = (0,v 0,v 1)
  rw [zero_add,hd.2]
  simp [recenter,original,MarkedDisks.place]

theorem axial_square (hs : Stage L s τ) (p : Plane)
    (hsmall : distSq s (axial D s τ p) ≤ (L/100/64)^2) :
    let X := axial D s τ p
    64*(X.1 - s)^2 ≤ X.2.1^2 + X.2.2^2 := by
  obtain ⟨e,h,h₁,h₂,rfl⟩ := hs
  let X := D.patch h τ 0 (p+center h)
  have hi : D.relation h τ 0 (h-X.1) ((h-X.2.1)^2 + (h-X.2.2)^2) :=
    D.incidence h₂ 0 (p+center h) 0
  rw [axial_rep D h₂] at hsmall ⊢
  have hx : (e*X.1-e*h)^2 = (h-X.1)^2 := by rw [← mul_sub,mul_pow,h₁.sq,one_mul,sub_sq_comm]
  change (e*X.1-e*h)^2 + (X.2.1-h)^2 + (X.2.2-h)^2 ≤ _ at hsmall
  change 64*(e*X.1-e*h)^2 ≤ (X.2.1-h)^2+(X.2.2-h)^2
  rw [hx] at hsmall ⊢
  have hh : 0 < L/100 := by linarith [D.positive]
  have ht := MarkedGraph.protected_square hh (D.motion h₂ 0).stage
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hi (by linarith)
  linarith

end WallSwitch
end
