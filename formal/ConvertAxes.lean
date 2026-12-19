import ConvertMeridian

/-!
# The four stationary axes at the terminal event

The three ordinary axes lie inside the sphere through the pole. At every
positive station the fourth axis has strictly larger radius, increasing
strictly all the way to its foot. All four axes lie strictly inside the
sphere through the noncentral triples of the old background.
-/

noncomputable section
open Set Filter Function Metric ChartMovie MarkedDisks
open MarkedBendBridge.Shorten
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Section)
open Attachments (Stations)

variable {a : Fin 3 → ℝ} {L q r : ℝ}

def core (a : Fin 3 → ℝ) (L : ℝ) (i : J) (q : ℝ) := solid a L i (q,0)

theorem core_first (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (q : ℝ) :
    core a L i.castSucc q = place i (L-q) L L := by
  rw [core,solid_first,first_port]
  fin_cases i <;> simp [pole,place,sub_eq_add_neg]

theorem first_sq (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (q : ℝ) :
    normSq (core a L i.castSucc q) = (L-q)^2 + L^2 + L^2 := by
  rw [core_first,normSq_place]

theorem first_centered (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (q : ℝ) :
    normSq (core a L i.castSucc q - pole L) = q^2 := by
  rw [core_first]
  fin_cases i <;> simp [normSq,pole,place]

theorem core_last (a : Fin 3 → ℝ) (L q : ℝ) :
    core a L 3 q = FourDisk.coords (MarkedBend.improved a L 1 (move L L q)) := by
  rw [core,solid_last]
  change coordMap (MarkedBend.improved a L 1 (move L L q) +
    MarkedFrame.frame a L 1 (move L L q) 0) = _
  rw [map_zero,add_zero]
  rfl

theorem last_sq (ha : signOK a) (L q : ℝ) :
    normSq (core a L 3 q) = (move L L q)^2 := by
  rw [core_last,FourDisk.sq_formula,EntireStem.raynorm ha,sq_abs]

theorem first_inside (a : Fin 3 → ℝ) (i : Fin 3) (hq : q ∈ Ioc (0 : ℝ) L) :
    normSq (core a L i.castSucc q) < 3*L^2 := by
  rw [first_sq]
  nlinarith [hq.1,hq.2]

theorem last_outside (ha : signOK a) (hL : 0 < L) (hq : 0 < q) :
    3*L^2 < normSq (core a L 3 q) := by
  have ht := (move_compare hL (right_mem_Icc.mpr hL.le) q).1.mpr hq
  have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt 3 * L)
    ((by positivity : 0 ≤ Real.sqrt 3 * L).trans ht.le)).mpr ht
  rwa [last_sq ha,← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),← mul_pow]

theorem core_bounds (ha : signOK a) (hL : 0 < L) (i : J)
    (hq : q ∈ Ioc (0 : ℝ) (stop L i)) :
    0 < normSq (core a L i q) ∧ normSq (core a L i q) ≤ (20*L)^2 := by
  revert hq
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change q ∈ Ioc (0 : ℝ) (stop L 3) → 0 < normSq (core a L 3 q) ∧ _
    intro hq
    have h₀ := (move_compare hL (right_mem_Icc.mpr hL.le) q).1.mpr hq.1
    have h₁ : move L L q ≤ 20*L := by
      rw [stop,split_last] at hq
      have he := (move_strict hL (right_mem_Icc.mpr hL.le)).monotone hq.2
      rwa [move_last hL (by linarith : 23*L/8 ≤ 20*L)] at he
    exact ⟨(by positivity : 0 < 3*L^2).trans (last_outside ha hL hq.1), by
      change normSq (core a L 3 q) ≤ _
      rw [last_sq ha]
      exact (sq_le_sq₀ ((by positivity : 0 ≤ Real.sqrt 3 * L).trans h₀.le)
        (by positivity)).mpr h₁⟩
  · rw [stop,split_first]
    intro hq
    refine ⟨?_,(first_inside a j hq).le.trans (by nlinarith [sq_nonneg L])⟩
    rw [first_sq]
    positivity

theorem core_clear (ha : signOK a) (hL : 0 < L) (i : J) (hq : L/10 ≤ q) :
    (L/12)^2 < normSq (core a L i q - pole L) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (L/12)^2 < normSq (core a L 3 q - pole L)
    have hm := (move_strict hL (right_mem_Icc.mpr hL.le)).monotone hq
    rw [move_first hL (by linarith : L/10 ≤ L/8),MarkedBendBridge.station] at hm
    let V := MarkedBend.improved a L 1 (move L L q)
    let X := MarkedBendBridge.originAt L
    have he : core a L 3 q - pole L = coordMap (V-X) := by
      rw [map_sub,core_last]
      rfl
    have h₁ : ‖V‖ = move L L q := (EntireStem.raynorm ha L 1 _).trans
      (abs_of_nonneg (by linarith [show 0 < Real.sqrt 3*L by positivity]))
    have h₂ : ‖X‖ = Real.sqrt 3 * L := MarkedBendBridge.origin_norm hL.le
    have h₃ := norm_sub_norm_le V X
    rw [h₁,h₂] at h₃
    rw [he]
    change (L/12)^2 < normSq (FourDisk.coords (V-X))
    rw [FourDisk.sq_formula]
    exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr (by linarith)
  · rw [first_centered]
    exact (sq_lt_sq₀ (by positivity) (by linarith)).mpr (by linarith)


theorem first_injective (a : Fin 3 → ℝ) (L : ℝ) {i j : Fin 3} (hq : 0 < q)
    (he : core a L i.castSucc q = core a L j.castSucc r) : i = j ∧ q = r := by
  rw [core_first,core_first] at he
  fin_cases i <;> fin_cases j <;> simp [place] at he ⊢ <;> first | exact he | grind

theorem last_injective (ha : signOK a) (hL : 0 < L) (hq : 0 < q) (hr : 0 < r)
    (he : core a L 3 q = core a L 3 r) : q = r := by
  have hpos (z) (hz : 0 < z) : 0 < move L L z :=
    (by positivity : 0 < Real.sqrt 3*L).trans
      ((move_compare hL (right_mem_Icc.mpr hL.le) z).1.mpr hz)
  have hh := congrArg normSq he
  rw [last_sq ha,last_sq ha,sq_eq_sq₀ (hpos q hq).le (hpos r hr).le] at hh
  exact (move_strict hL (right_mem_Icc.mpr hL.le)).injective hh

def localAxis (a : Fin 3 → ℝ) (L : ℝ) (z : Stations (stop L)) := core a L z.val.1 z.val.2

theorem axis_injective (ha : signOK a) (hL : 0 < L) : Injective (localAxis a L) := by
  rintro ⟨⟨i,q⟩,hq⟩ ⟨⟨j,r⟩,hr⟩ he
  change q ∈ Ioc (0 : ℝ) (stop L i) at hq
  change r ∈ Ioc (0 : ℝ) (stop L j) at hr
  change core a L i q = core a L j r at he
  apply Subtype.ext
  change (i,q) = (j,r)
  have hmix (k : Fin 3) {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) L) (hv : 0 < v) :
      core a L k.castSucc u ≠ core a L 3 v :=
    fun h => (first_inside a k hu).not_ge
      ((last_outside ha hL hv).le.trans_eq (congrArg normSq h.symm))
  revert hq hr he
  refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
  · intro hq hr he
    rw [last_injective ha hL hq.1 hr.1 he]
  · rw [stop,split_first]
    intro hq hr he
    exact (hmix l hr hq.1 he.symm).elim
  · rw [stop,split_first]
    intro hq hr he
    exact (hmix k hq hr.1 he).elim
  · intro hq _ he
    obtain ⟨rfl,rfl⟩ := first_injective a L hq.1 he
    rfl

end SphereQ.Convert
end
#print axioms SphereQ.Convert.axis_injective
#print axioms SphereQ.Convert.core_clear
