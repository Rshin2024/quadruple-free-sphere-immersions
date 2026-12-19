import EventIncrements

/-!
# Simultaneous normal form for four cooriented trace hypersurfaces

The input consists of smooth defining functions in the physical variables
(time, space). The two rank conditions are on their actual differential.
The common kernel condition for each triple is imposed only on spatial
directions. The output is a time-preserving smooth coordinate germ and
its inverse, with the four coorientations and an arbitrary chosen octant.
-/

noncomputable section
open Filter MarkedDisks
open scoped ContDiff Topology

namespace ChartMovie.Crossing

/-- The spatial normals of the triple omitting i have zero common kernel. -/
def SpatialTriples (A : World →L[ℝ] Levels) : Prop :=
  ∀ (i : Fin 4) (v : Pt), (∀ j, j ≠ i → A (0,v) j = 0) → v = 0

structure Transverse (G : World → Levels) : Prop where
  zero : G 0 = 0
  smooth : Smooth0 G
  full : Function.Injective (fderiv ℝ G 0)
  triples : SpatialTriples (fderiv ℝ G 0)

def physicalTime (H : Levels → World) (x : Levels) := (H x).1

variable {G : World → Levels} {H : Levels → World}

theorem physical_derivative (h : Inverse0 G H) (v : Levels) :
    fderiv ℝ (physicalTime H) 0 v = (fderiv ℝ H 0 v).1 := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := H 0)).comp 0
    (h.inv_smooth.at_zero.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv v

/-- If an inverse coordinate axis had horizontal tangent, the spatial
normals of the other three sheets would annihilate a nonzero vector. -/
theorem coefficient_ne (hg : Transverse G) (h : Inverse0 G H) (i : Fin 4) :
    coefficient (physicalTime H) i ≠ 0 := by
  let e : Levels := Pi.single i 1
  let w := fderiv ℝ H 0 e
  have hw : fderiv ℝ G 0 w = e := h.symm.derivative e
  intro hz
  rw [coefficient, physical_derivative h] at hz
  have h0 : w.1 = 0 := hz
  have h1 : w.2 = 0 := by
    apply hg.triples i
    intro j hj
    rw [show ((0 : ℝ), w.2) = w by rw [← h0], hw]
    simp [e, hj]
  have he : w = 0 := Prod.ext h0 h1
  have hen : e i = 1 := by simp [e]
  rw [← hw, he, map_zero] at hen
  exact zero_ne_one hen

/-- The sign of the cooriented i-th sheet on the later side at the
nearby triple of the other three sheets. -/
def side (H : Levels → World) (i : Fin 4) := polarity (coefficient (physicalTime H) i)

def signs (H : Levels → World) (ε : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ε i * side H i.castSucc

theorem signs_ok {ε : Fin 3 → ℝ} (hε : signOK ε) : signOK (signs H ε) :=
  fun i => IsSign.mul (hε i) (polarity_sign _)

def axis : Fin 3 → Pt → ℝ := ![Prod.fst, fun X => X.2.1, fun X => X.2.2]

def pack (a : Fin 3 → ℝ) : Levels →L[ℝ] World :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => (y 0 + y 1 + y 2 + y 3, a 0 * y 0, a 1 * y 1, a 2 * y 2)
    map_add' := by
      intro x y
      simp only [Pi.add_apply, Prod.mk_add_mk]
      congr 1
      · ring
      · simp [mul_add]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_mk]
      ext <;> simp <;> ring }

theorem pack_axis (a : Fin 3 → ℝ) (y : Levels) (i : Fin 3) :
    axis i (pack a y).2 = a i * y i.castSucc := by
  fin_cases i <;> rfl

theorem pack_height {a : Fin 3 → ℝ} (ha : signOK a) (y : Levels) :
    (pack a y).1 - MarkedLabels.height a (pack a y).2 = y 3 := by
  change y 0 + y 1 + y 2 + y 3 -
    (a 0 * (a 0 * y 0) + a 1 * (a 1 * y 1) + a 2 * (a 2 * y 2)) = _
  rw [← mul_assoc, IsSign.sq (ha 0), ← mul_assoc, IsSign.sq (ha 1),
    ← mul_assoc, IsSign.sq (ha 2)]
  ring

theorem pack_injective {a : Fin 3 → ℝ} (ha : signOK a) :
    Function.Injective (pack a) := by
  intro x y h
  have he (i : Fin 3) : x i.castSucc = y i.castSucc := by
    apply mul_left_cancel₀ (IsSign.ne (ha i))
    rw [← pack_axis, ← pack_axis, h]
  have hf : x 3 = y 3 := by rw [← pack_height ha x, ← pack_height ha y, h]
  ext i
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact hf

def liftSpace (χ : World → Pt) (w : World) : World := (w.1, χ w)

/-- The signs in the plane equations are relative to the original
defining functions. Positive spatial coordinates give the chosen octant. -/
def Equations (G : World → Levels) (χ : World → Pt) (ε a : Fin 3 → ℝ) (σ : ℝ)
    (w : World) : Prop :=
  (∀ i : Fin 3, SameSide (ε i * axis i (χ w)) (G w i.castSucc)) ∧
  SameSide (σ * (w.1 - MarkedLabels.height a (χ w))) (G w 3)

structure NormalForm (G : World → Levels) (χ : World → Pt) (ε a : Fin 3 → ℝ)
    (σ : ℝ) : Prop where
  signs : signOK a
  fourth : IsSign σ
  zero : χ 0 = 0
  smooth : Smooth0 χ
  rank : Function.Injective (fderiv ℝ (liftSpace χ) 0)
  planes : ∀ᶠ w in 𝓝 0, Equations G χ ε a σ w

variable {ε a : Fin 3 → ℝ} {σ : ℝ} {χ : World → Pt}

theorem NormalForm.spatial_rank (h : NormalForm G χ ε a σ) :
    Function.Injective (fderiv ℝ (fun x : Pt => χ (0,x)) 0) := by
  let j := ContinuousLinearMap.inr ℝ ℝ Pt
  have hd := (h.smooth.at_zero.differentiableAt (by simp)).hasFDerivAt
  have hj := hd.comp (0 : Pt) (f := ⇑j) j.hasFDerivAt
  have hk := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : World))).prodMk hd
  intro x y e
  have he : fderiv ℝ χ 0 (0,x) = fderiv ℝ χ 0 (0,y) := by
    change fderiv ℝ (χ ∘ ⇑j) 0 x = fderiv ℝ (χ ∘ ⇑j) 0 y at e
    rw [hj.fderiv] at e
    exact e
  have hxy : ((0 : ℝ), x) = (0, y) := by
    apply h.rank
    unfold liftSpace
    rw [hk.fderiv]
    exact Prod.ext rfl he
  exact congrArg Prod.snd hxy

theorem NormalForm.inverse (h : NormalForm G χ ε a σ) :
    ∃ ψ : World → Pt, Inverse0 (liftSpace χ) (liftSpace ψ) := by
  have hz : liftSpace χ 0 = 0 := Prod.ext rfl h.zero
  have hs : Smooth0 (liftSpace χ) := by
    filter_upwards [h.smooth] with w hw
    exact contDiffAt_fst.prodMk hw
  obtain ⟨g,hg⟩ := smooth_inverse hz hs h.rank rfl
  let ψ := fun w => (g w).2
  have he : liftSpace ψ =ᶠ[𝓝 0] g := by
    filter_upwards [hg.right] with w hw
    exact Prod.ext (congrArg Prod.fst hw).symm rfl
  have hψ : ψ 0 = 0 := congrArg Prod.snd hg.inv_zero
  refine ⟨ψ, hz, Prod.ext rfl hψ, hs, ?_, ?_, ?_⟩
  · filter_upwards [hg.inv_smooth] with w hw
    exact contDiffAt_fst.prodMk hw.snd
  · filter_upwards [(hs.tends hz).eventually he, hg.left] with w hw hw'
    exact hw.trans hw'
  · filter_upwards [he,hg.right] with w hw hw'
    exact (congrArg (liftSpace χ) hw).trans hw'

theorem normal_form_for_inverse (hg : Transverse G) (h : Inverse0 G H)
    (hε : signOK ε) : ∃ χ, NormalForm G χ ε (signs H ε) (side H 3) := by
  let T := physicalTime H
  let a := signs H ε
  have ha : signOK a := signs_ok hε
  have ht : Smooth0 T := by
    filter_upwards [h.inv_smooth] with x hx
    exact hx.fst
  have hn : ∀ i, coefficient T i ≠ 0 := coefficient_ne hg h
  let Y := increments T ∘ G
  let F := pack a ∘ Y
  let χ := fun w => (F w).2
  have hy : Smooth0 Y := (increments_smooth ht).comp h.smooth h.zero
  have hy0 : Y 0 = 0 := by simp [Y, h.zero, increments_zero]
  have hf : Smooth0 F :=
    Smooth0.comp (Eventually.of_forall fun _ => (pack a).contDiff.contDiffAt) hy hy0
  have hf0 : F 0 = 0 := by simp [F, hy0]
  have htime : ∀ᶠ w in 𝓝 0, (F w).1 = w.1 := by
    filter_upwards [h.left] with w hw
    have htz : T 0 = 0 := congrArg Prod.fst h.inv_zero
    exact (telescope T (G w)).trans ((sub_eq_self.mpr htz).trans (congrArg Prod.fst hw))
  refine ⟨χ, ha, polarity_sign _, congrArg Prod.snd hf0, ?_, ?_, ?_⟩
  · filter_upwards [hf] with w hw
    exact hw.snd
  · have he : liftSpace χ =ᶠ[𝓝 0] F := by
      filter_upwards [htime] with w hw
      exact Prod.ext hw.symm rfl
    have hi := (increments_smooth ht).at_zero.differentiableAt (by simp)
    have hi' : DifferentiableAt ℝ (increments T) (G 0) := by rw [h.zero]; exact hi
    rw [he.fderiv_eq]
    unfold F
    rw [fderiv_comp _ (pack a).differentiableAt (hy.at_zero.differentiableAt (by simp)),
      (pack a).fderiv]
    unfold Y
    rw [fderiv_comp _ hi' (h.smooth.at_zero.differentiableAt (by simp)), h.zero]
    exact (pack_injective ha).comp ((increments_rank ht hn).comp h.injective)
  · filter_upwards [htime, (h.smooth.tends h.zero).eventually (increments_signs ht hn)]
      with w hw hsgn
    constructor
    · intro i
      have he : ε i * a i = side H i.castSucc := by
        change ε i * (ε i * side H i.castSucc) = _
        rw [← mul_assoc, IsSign.sq (hε i), one_mul]
      change SameSide (ε i * axis i (pack a (Y w)).2) _
      rw [pack_axis, ← mul_assoc, he]
      exact hsgn i.castSucc
    · have he : w.1 - MarkedLabels.height a (χ w) = Y w 3 := by
        rw [← hw]
        exact pack_height ha (Y w)
      rw [he]
      exact hsgn 3

theorem simultaneous_normal_form (hg : Transverse G) (hε : signOK ε) :
    ∃ H χ ψ, Inverse0 G H ∧ (∀ i, coefficient (physicalTime H) i ≠ 0) ∧
      NormalForm G χ ε (signs H ε) (side H 3) ∧ Inverse0 (liftSpace χ) (liftSpace ψ) := by
  obtain ⟨H,h⟩ := smooth_inverse hg.zero hg.smooth hg.full rank_world
  obtain ⟨χ,hχ⟩ := normal_form_for_inverse hg h hε
  obtain ⟨ψ,hψ⟩ := hχ.inverse
  exact ⟨H,χ,ψ,h,coefficient_ne hg h,hχ,hψ⟩

end ChartMovie.Crossing
end

#print axioms ChartMovie.Crossing.simultaneous_normal_form
