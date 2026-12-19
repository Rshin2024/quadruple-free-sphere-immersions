import RelativeMatrix

/-!
# Coordinate conventions for the signed counts

The middle parametrization reverses the order of the two plane
coordinates. This is the convention of MarkedLabels.orient.
-/

noncomputable section
open Set Function Filter Module MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev TripleMap := Fin 3 → Plane → Pt
abbrev TestPoint := Plane × ℝ

def pairVec (u v : ℝ) : Plane := WithLp.toLp 2 ![u,v]

def threeSource : TripleSource ≃ₗ[ℝ] Vec 6 where
  toFun p := ![p 0 0,p 0 1,p 1 1,p 1 0,p 2 0,p 2 1]
  invFun z := ![pairVec (z 0) (z 1),pairVec (z 3) (z 2),pairVec (z 4) (z 5)]
  left_inv p := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

def threeTarget : (Pt × Pt) ≃ₗ[ℝ] Vec 6 where
  toFun p := ![p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2.1,p.2.2.2]
  invFun z := ((z 0,z 1,z 2),z 3,z 4,z 5)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

def testSource : TestPoint ≃ₗ[ℝ] Vec 3 where
  toFun p := ![p.1 0,p.1 1,p.2]
  invFun z := (pairVec (z 0) (z 1),z 2)
  left_inv p := by apply Prod.ext; · ext i; fin_cases i <;> rfl
                   · rfl
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

def testTarget : Pt ≃ₗ[ℝ] Vec 3 where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun z := (z 0,z 1,z 2)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

def eThree : (Pt × Pt) ≃L[ℝ] TripleSource :=
  (threeTarget.trans threeSource.symm).toContinuousLinearEquiv

def eTest : Pt ≃L[ℝ] TestPoint :=
  (testTarget.trans testSource.symm).toContinuousLinearEquiv

private theorem jac_columns {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {n : ℕ} (b : E ≃ₗ[ℝ] Vec n) (c : Z ≃ₗ[ℝ] Vec n) {f : E → Z} {x : E}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j, c (fderiv ℝ f x (b.symm (Pi.single j 1))) = fun i => M i j) :
    jac (c.trans b.symm).toContinuousLinearEquiv f x = M.det := by
  let B := Basis.ofEquivFun b
  have hb (j : Fin n) : B j = b.symm (Pi.single j 1) := by
    apply b.injective
    rw [b.apply_symm_apply]
    ext i
    rw [← Basis.ofEquivFun_repr_apply, Basis.repr_self,Finsupp.single_apply,Pi.single_apply]
    simp [eq_comm]
  rw [jac,ContinuousLinearMap.det,← LinearMap.det_toMatrix B]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,hb,Basis.ofEquivFun_repr_apply]
  change b (b.symm (c (fderiv ℝ f x (b.symm (Pi.single j 1))))) i = M i j
  rw [b.apply_symm_apply,h]

def difference (f : TripleMap) (p : TripleSource) : Pt × Pt :=
  (f 0 (p 0) - f 2 (p 2),f 1 (p 1) - f 2 (p 2))

theorem difference_zero (f : TripleMap) (p : TripleSource) :
    difference f p = 0 ↔ ∀ i, f i (p i) = f 2 (p 2) := by
  change (f 0 (p 0) - f 2 (p 2),f 1 (p 1) - f 2 (p 2)) = (0,0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2; rfl,fun h => ⟨h 0,h 1⟩⟩

theorem difference_deriv {f : TripleMap} {p : TripleSource}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (p i)) (q : TripleSource) :
    fderiv ℝ (difference f) p q =
      difference (fun i => fderiv ℝ (f i) (p i)) q := by
  have hi (i) := (hf i).hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) i p)
  have he := (((hi 0).sub (hi 2)).prodMk ((hi 1).sub (hi 2))).fderiv
  exact DFunLike.congr_fun he q

private theorem three_col (j : Fin 6) :
    threeSource.symm (Pi.single j 1) =
      ![(![basis 0,0,0] : TripleSource),![basis 1,0,0],![0,basis 1,0],![0,basis 0,0],
        ![0,0,basis 0],![0,0,basis 1]] j := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> rfl

private theorem test_col (j : Fin 3) :
    testSource.symm (Pi.single j 1) = ![(basis 0,0),(basis 1,0),(0,1)] j := by
  apply Prod.ext
  · ext k; fin_cases j <;> fin_cases k <;> rfl
  · fin_cases j <;> rfl

set_option maxHeartbeats 600000 in
theorem difference_jac {f : TripleMap} {p : TripleSource}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (p i)) :
    jac eThree (difference f) p = (ordered f (fun _ => 1) p).det := by
  let A (i) := fderiv ℝ (f i) (p i)
  let a := A 0 (basis 0)
  let b := A 0 (basis 1)
  let c := A 1 (basis 1)
  let d := A 1 (basis 0)
  let e := A 2 (basis 0)
  let g := A 2 (basis 1)
  have he : (ordered f (fun _ => 1) p).det = (matrix a b c d e g).det :=
    (matrix_det a b c d e g).symm
  rw [he]
  apply jac_columns threeSource threeTarget
  intro j
  rw [three_col,difference_deriv hf]
  fin_cases j <;> simp [difference] <;> ext i <;> fin_cases i <;> rfl

theorem ordered_jac {f : TripleMap} {p : TripleSource}
    (hf : ∀ i, DifferentiableAt ℝ (f i) (p i)) (c : Fin 3 → ℝ) :
    (ordered f c p).det = κ c * jac eThree (difference f) p := by
  rw [difference_jac hf]
  simp [ordered,rows,κ,Matrix.det_fin_three]
  ring

def normal4 (g : Plane → Pt) (q : Plane) :=
  MarkedLabels.cross (fderiv ℝ g q (basis 0)) (fderiv ℝ g q (basis 1))

def test (g : Plane → Pt) (γ : ℝ → Pt) (z : TestPoint) := g z.1 - γ z.2

theorem test_deriv {g : Plane → Pt} {γ : ℝ → Pt} {v : Pt} {q : Plane} {s : ℝ}
    (hg : DifferentiableAt ℝ g q) (hγ : HasDerivAt γ v s) (z : TestPoint) :
    fderiv ℝ (test g γ) (q,s) z = fderiv ℝ g q z.1 - z.2 • v := by
  have ha := hg.hasFDerivAt.comp (q,s) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q,s)))
  have hb := hγ.hasFDerivAt.comp (q,s) (hasFDerivAt_snd (𝕜 := ℝ) (p := (q,s)))
  exact DFunLike.congr_fun (ha.sub hb).fderiv z

theorem test_jac {g : Plane → Pt} {γ : ℝ → Pt} {v : Pt} {q : Plane} {s : ℝ}
    (hg : DifferentiableAt ℝ g q) (hγ : HasDerivAt γ v s) :
    jac eTest (test g γ) (q,s) = -pairing (normal4 g q) v := by
  let a := fderiv ℝ g q (basis 0)
  let b := fderiv ℝ g q (basis 1)
  let M : Rows := !![a.1,b.1,-v.1;a.2.1,b.2.1,-v.2.1;a.2.2,b.2.2,-v.2.2]
  have he : M.det = -pairing (normal4 g q) v := by
    simp [M,normal4,pairing,MarkedLabels.cross,a,b,Matrix.det_fin_three]
    ring
  rw [← he]
  apply jac_columns testSource testTarget
  intro j
  rw [test_col,test_deriv hg hγ]
  fin_cases j <;> simp <;> ext i <;> fin_cases i <;> rfl

end SphereQ.Relative
end
