import OrthoVector

/-!
# Positive completion of a rank-two field

The normal column is the cofactor matrix applied to the unit radial
vector. This choice varies smoothly, avoids local choices of tangent
basis, and gives determinant equal to the squared norm of that column.
-/
noncomputable section
open Set Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace SphereQ
namespace Orthogonalize


variable {A : S → Mat} {x : S}

def cof (a b c : V) (r s t : ℝ) :=
  r • wedge b c + s • wedge c a + t • wedge a b

theorem cof_cycle (a b c : V) (r s t : ℝ) :
    cof a b c r s t = cof b c a s t r := by unfold cof; abel

theorem cof_first {a b c : V} {r s t : ℝ}
    (h : r • a + s • b + t • c = 0) (h1 : r^2+s^2+t^2=1) :
    r • cof a b c r s t = wedge b c := by
  have h₂ := congrArg (wedge c) h
  simp only [wedge_add_right,wedge_smul_right,wedge_self,smul_zero,add_zero,
    wedge_zero,show wedge c b = -wedge b c from wedge_swap _ _,smul_neg] at h₂
  have h₃ := congrArg (fun v => wedge v b) h
  simp only [wedge_add_left,wedge_smul_left,wedge_self,smul_zero,add_zero,
    zero_wedge,show wedge c b = -wedge b c from wedge_swap _ _,smul_neg] at h₃
  ext i
  have h₂i := congrArg (fun v : V => v i) h₂
  have h₃i := congrArg (fun v : V => v i) h₃
  simp only [cof,PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,PiLp.zero_apply,
    smul_eq_mul] at h₂i h₃i ⊢
  linear_combination (wedge b c i) * h1 + s * h₂i + t * h₃i

def normal (M : Mat) (p : V) :=
  cof (M (basis 0)) (M (basis 1)) (M (basis 2)) (p 0) (p 1) (p 2)

theorem kernel_radial (hi : BundleMono A) (hz : ∀ x, A x x.val = 0)
    (x : S) (v : V) (hv : A x v = 0) :
    v = ⟪v,x.val⟫ • x.val := by
  apply sub_eq_zero.mp
  apply hi x
  · rw [inner_sub_left,real_inner_smul_left,unit_sphere,mul_one,sub_self]
  · rw [map_sub,hv,map_smul,hz,smul_zero,sub_self]

theorem pair_nonzero (hi : BundleMono A) (hz : ∀ x, A x x.val = 0)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hx : x.val i ≠ 0) :
    wedge (A x (basis j)) (A x (basis l)) ≠ 0 := by
  apply wedge_nonzero
  intro a b h
  let v := a • basis j + b • basis l
  have hv : A x v = 0 := by unfold v; rw [map_add,map_smul,map_smul]; exact h
  have hr := kernel_radial hi hz x v hv
  have h₀ : ⟪v,x.val⟫ = 0 := by
    have hh : v i = ⟪v,x.val⟫ * x.val i := congrArg (fun p : V => p i) hr
    have h1 : v i = 0 := by simp [v,hij,hil]
    exact (mul_eq_zero.mp (hh.symm.trans h1)).resolve_right hx
  rw [h₀,zero_smul] at hr
  have ha := congrArg (fun p : V => p j) hr
  have hb := congrArg (fun p : V => p l) hr
  exact ⟨by simpa [v,hjl] using ha,by simpa [v,hjl.symm] using hb⟩

theorem normal_nonzero (hi : BundleMono A) (hz : ∀ x, A x x.val = 0)
    (x : S) : normal (A x) x.val ≠ 0 := by
  let a := A x (basis 0)
  let b := A x (basis 1)
  let c := A x (basis 2)
  let r := x.val 0
  let s := x.val 1
  let t := x.val 2
  have h : r • a + s • b + t • c = 0 := (expansion (A x) x.val).symm.trans (hz x)
  have h1 : r^2+s^2+t^2=1 := unit_sum x
  intro hn
  change cof a b c r s t = 0 at hn
  by_cases hr : r = 0
  · rw [cof_cycle] at hn
    have h' : s • b + t • c + r • a = 0 := by rw [← h]; abel
    have h1' : s^2+t^2+r^2=1 := by linarith
    by_cases hs : s = 0
    · rw [cof_cycle] at hn
      have ht : x.val 2 ≠ 0 := by
        change t ≠ 0
        intro h0
        norm_num [h0,hr,hs] at h1
      have h'' : t • c + r • a + s • b = 0 := by rw [← h]; abel
      have he := cof_first h'' (by linarith)
      rw [hn,smul_zero] at he
      exact pair_nonzero hi hz (j:=0) (l:=1) (by decide) (by decide) (by decide) ht he.symm
    have he := cof_first h' h1'
    rw [hn,smul_zero] at he
    exact pair_nonzero hi hz (i:=1) (j:=2) (l:=0) (by decide) (by decide) (by decide) hs he.symm
  have he := cof_first h h1
  rw [hn,smul_zero] at he
  exact pair_nonzero hi hz (i:=0) (j:=1) (l:=2) (by decide) (by decide) (by decide) hr he.symm

def complete (M : Mat) (p : V) : Mat :=
  let n := normal M p
  cols (M (basis 0) + p 0 • n) (M (basis 1) + p 1 • n) (M (basis 2) + p 2 • n)

theorem complete_apply (M : Mat) (p v : V) :
    complete M p v = M v + ⟪v,p⟫ • normal M p := by
  rw [expansion M v,dot]
  simp only [complete,cols_apply,smul_add,smul_smul,add_smul]
  abel

theorem tangent (M : Mat) (p v : V) (h : ⟪v,p⟫ = 0) : complete M p v = M v := by
  rw [complete_apply,h,zero_smul,add_zero]

theorem vol_add (a b c n : V) (r s t : ℝ) :
    volume (a+r • n) (b+s • n) (c+t • n) =
    volume a b c + ⟪cof a b c r s t,n⟫ := by
  have hh : volume a n c = volume c a n := (volume_cycle c a n).symm
  have hh' : volume n b c = volume b c n := volume_cycle _ _ _
  unfold volume at hh hh' ⊢
  simp only [wedge_add_left,wedge_add_right,wedge_smul_left,wedge_smul_right,
    wedge_self,smul_zero,add_zero,inner_add_left,inner_add_right,inner_smul_right,
    real_inner_smul_left,wedge_left,wedge_right,cof]
  rw [hh,hh']
  ring

theorem det_complete (M : Mat) (p : V) :
    (complete M p).det = M.det + ‖normal M p‖^2 := by
  simp only [complete,det_cols,vol_add,det_formula M,normal,real_inner_self_eq_norm_sq]

theorem complete_pos (hi : BundleMono A) (hz : ∀ x, A x x.val = 0)
    (x : S) : 0 < (complete (A x) x.val).det := by
  have h0 : (A x).det = 0 := det_zero_iff.mpr (fun h =>
    ne_zero_of_mem_unit_sphere x (h ((hz x).trans (map_zero _).symm)))
  rw [det_complete,h0,zero_add]
  exact sq_pos_of_pos (norm_pos_iff.mpr (normal_nonzero hi hz x))

end Orthogonalize
end SphereQ
end
