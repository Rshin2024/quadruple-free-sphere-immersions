import FullGPCharts

/-!
# Removing the diagonal from the coincidence equations

Subtracting the last value removes the common target variable. In
these coordinates the equation for the value is redundant. A
nonzero covector annihilating the remaining derivative must involve
every sheet if each smaller incidence problem is regular.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {n k : ℕ} {F : Movie}

def remove (k : ℕ) : Equations (k+1) →L[ℝ] Equations k :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj i.castSucc : Equations (k+1) →L[ℝ] Y) -
      (ContinuousLinearMap.proj (Fin.last k) : Equations (k+1) →L[ℝ] Y)

theorem remove_apply (v : Equations (k+1)) (i : Fin k) :
    remove k v i = v i.castSucc - v (Fin.last k) := rfl

theorem remove_onto (k) : Surjective (remove k) := by
  intro v
  refine ⟨Fin.snoc v 0,?_⟩
  funext i
  rw [remove_apply,Fin.snoc_last,Fin.snoc_castSucc,sub_zero]

theorem remove_constant (k) (w : Y) : remove k (fun _ => w) = 0 :=
  funext fun _ => sub_self _

theorem remove_kernel {v : Equations (k+1)} (h : remove k v = 0) :
    ∀ i, v i = v (Fin.last k) :=
  Fin.lastCases rfl (fun i => sub_eq_zero.mp (congrFun h i))

def rows (F : Movie) (c : Fin n → S) (z : Variables n) : Equations n :=
  fun i => F z.1 (param (c i) (z.2 i))

def reduced (F : Movie) (c : Fin (k+1) → S) (z : Variables (k+1)) :=
  remove k (rows F c z)

theorem rows_smooth (hf : Smooth F) (c : Fin n → S) : ContDiff ℝ ∞ (rows F c) := by
  apply contDiff_pi.mpr
  intro i
  exact (spatial_smooth hf (c i)).comp
    (contDiff_fst.prodMk ((contDiff_apply ℝ P i).comp contDiff_snd))

theorem rows_deriv (hf : Smooth F) (c : Fin n → S) (z v : Variables n) (i : Fin n) :
    fderiv ℝ (rows F c) z v i =
      (fderiv ℝ (traceIn F (c i)) (z.1,z.2 i) (v.1,v.2 i)).2 := by
  have hr := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk
    ((hasFDerivAt_apply i z.2).comp z hasFDerivAt_snd)
  have h₁ := (((trace_smooth hf (c i)).differentiable (by simp)
    (z.1,z.2 i)).hasFDerivAt.comp z (f:=fun w => (w.1,w.2 i)) hr).snd
  have h₂ := (hasFDerivAt_apply i (rows F c z)).comp z
    ((rows_smooth hf c).differentiable (by simp) z).hasFDerivAt
  exact DFunLike.congr_fun (h₂.unique h₁) v

theorem reduced_deriv (hf : Smooth F) (c : Fin (k+1) → S) (z : Variables (k+1)) :
    fderiv ℝ (reduced F c) z = (remove k).comp (fderiv ℝ (rows F c) z) :=
  ((remove k).hasFDerivAt.comp z ((rows_smooth hf c).differentiable (by simp) z).hasFDerivAt).fderiv

theorem reduced_zero {c : Fin (k+1) → S} {z : Data (k+1)} (h : system F c z = 0) :
    reduced F c (z.1,z.2.1) = 0 := by
  have he : rows F c (z.1,z.2.1) = fun _ => z.2.2 :=
    funext fun i => sub_eq_zero.mp (congrFun h i)
  rw [reduced,he,remove_constant]

theorem recover_rank (hf : Smooth F) {c : Fin (k+1) → S} {z : Data (k+1)}
    (h : Surjective (fderiv ℝ (reduced F c) (z.1,z.2.1))) :
    Surjective (fderiv ℝ (system F c) z) := by
  intro a
  rw [reduced_deriv hf] at h
  obtain ⟨v,hv⟩ := h (remove k a)
  let b := fderiv ℝ (rows F c) (z.1,z.2.1) v - a
  have hb : remove k b = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr hv)
  refine ⟨(v.1,v.2,b (Fin.last k)),?_⟩
  funext i
  rw [system_derivative hf,← remove_kernel hb i]
  change (fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i) (v.1,v.2 i)).2 -
    (fderiv ℝ (rows F c) (z.1,z.2.1) v i - a i) = a i
  rw [rows_deriv hf,sub_sub_cancel]

theorem one_system (hf : Smooth F) : RegularSystems F 1 := by
  intro b z _ _ _ a
  refine ⟨(0,0,-a 0),?_⟩
  funext i
  rw [system_derivative hf]
  fin_cases i
  change (fderiv ℝ (traceIn F (origin (b 0))) (z.1,z.2.1 0) (0:Patch)).2 - -a 0 = a 0
  rw [map_zero,Prod.snd_zero,zero_sub,neg_neg]

def Deleted (A : Variables (k+1) →L[ℝ] Equations (k+1)) : Prop :=
  ∀ (i : Fin (k+1)) (a : Equations (k+1)), ∃ v y, ∀ j, j ≠ i → A v j - y = a j

theorem deletion (hf : Smooth F) (h : RegularSystems F k)
    {b : Fin (k+1) → Bool} {z : Data (k+1)} (ht : z.1 ∈ OpenI)
    (hi : Injective (points (origin ∘ b) z)) (he : system F (origin ∘ b) z = 0) :
    Deleted (fderiv ℝ (rows F (origin ∘ b)) (z.1,z.2.1)) := by
  intro i a
  let z' : Data k := (z.1,z.2.1 ∘ i.succAbove,z.2.2)
  have hsmall : Surjective (fderiv ℝ (system F (origin ∘ b ∘ i.succAbove)) z') :=
    h (b ∘ i.succAbove) z' ht (hi.comp Fin.succAbove_right_injective)
      (funext fun j => congrFun he (i.succAbove j))
  obtain ⟨u,hu⟩ := hsmall (a ∘ i.succAbove)
  let q : Fin (k+1) → P := i.insertNth 0 u.2.1
  refine ⟨(u.1,q),u.2.2,fun j hj => ?_⟩
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hj
  have hq : q (i.succAbove r) = u.2.1 r := by simp [q]
  rw [rows_deriv hf]
  change (fderiv ℝ (traceIn F (origin (b (i.succAbove r)))) (z.1,z.2.1 (i.succAbove r))
    (u.1,q (i.succAbove r))).2 - u.2.2 = _
  rw [hq]
  exact (system_derivative hf (origin ∘ b ∘ i.succAbove) z' u r).symm.trans (congrFun hu r)

theorem all_components {A : Variables (k+1) →L[ℝ] Equations (k+1)}
    (h : Deleted A) {l : Equations k →L[ℝ] ℝ} (hn : l ≠ 0)
    (hl : l.comp ((remove k).comp A) = 0) (i : Fin (k+1)) :
    ∃ w : Y, l (remove k (Pi.single i w)) = 1 := by
  let L := l.comp ((remove k).comp (ContinuousLinearMap.single ℝ (fun _ : Fin (k+1) => Y) i))
  apply Access.form_right (n:=L)
  intro hzero
  apply hn
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := remove_onto k z
  obtain ⟨v,y,hv⟩ := h i a
  let b := a i - (A v i - y)
  have he : a = (A v - fun _ => y) + Pi.single i b := by
    funext j
    rw [Pi.add_apply,Pi.sub_apply]
    by_cases hji : j = i
    · subst j; rw [Pi.single_eq_same]; exact (add_sub_cancel _ _).symm
    rw [Pi.single_eq_of_ne hji,add_zero,hv j hji]
  have h₁ : l (remove k (A v)) = 0 := DFunLike.congr_fun hl v
  have h₂ : l (remove k (Pi.single i b)) = 0 := DFunLike.congr_fun hzero b
  rw [he,map_add,map_sub,remove_constant,sub_zero,map_add,h₁,h₂,add_zero]
  rfl

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.all_components
