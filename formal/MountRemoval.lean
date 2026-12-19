import MountStage

/-!
# Successive smooth removal of the mounted fingers

Each radius stops at 1/100. During retraction the disk stays in its
own descending region, so the same three-way fibre estimate applies
even when the stem passes through another sphere. The final map agrees
pointwise with the starting immersion.
-/

noncomputable section
namespace Mount
open Set Filter Topology
open TestSpheres (Pt Param z radiusSq radius stop Ready)
open SphereQ (S Map U)
open scoped ContDiff

def stopPoint (i : Fin 5) : Param := (stop i (1/100),0)
def ramp (t : ℝ) := Real.smoothTransition t
def shrink (q p : Param) (t : ℝ) : Param := (q.1 + ramp t * (p.1-q.1),0)
def retract (i : Fin 5) (n : ℕ) (t : ℝ) (j : Fin 5) :=
  if i = j then 1-ramp t else weights i.val n j

theorem ramp_range (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem ramp_smooth : ContDiff ℝ ∞ ramp := Real.smoothTransition.contDiff
@[simp] theorem ramp_zero : ramp 0 = 0 := Real.smoothTransition.zero
@[simp] theorem ramp_one : ramp 1 = 1 := Real.smoothTransition.one

theorem shrink_smooth (q p : Param) : ContDiff ℝ ∞ (shrink q p) :=
  (contDiff_const.add (ramp_smooth.mul contDiff_const)).prodMk contDiff_const

theorem shrink_zero {q : Param} (p : Param) (hq : q.2 = 0) : shrink q p 0 = q := by
  apply Prod.ext <;> simp [shrink,hq]

theorem shrink_one (q : Param) {p : Param} (hp : p.2 = 0) : shrink q p 1 = p := by
  apply Prod.ext <;> simp [shrink,hp]

variable {m n : ℕ} {q p : Param} {i j : Fin 5}

theorem stop_negative (i : Fin 5) : (stopPoint i).1 < 0 :=
  TestSpheres.stop_negative i (by norm_num) (by norm_num)

theorem stop_stage (i : Fin 5) (n : ℕ) : Stage i.val n (stopPoint i) := by
  refine ⟨by linarith [stop_negative i],by norm_num [stopPoint],fun j hj => ?_⟩
  have he : TestSpheres.sq (TestSpheres.center (z i)) ≤ TestSpheres.sq (TestSpheres.center (z j)) :=
    TestSpheres.center_increasing.monotone (show i ≤ j from hj.1)
  simp only [radiusSq,stopPoint,stop]
  linarith

theorem stop_next (i : Fin 5) (n : ℕ) : Stage (i.val+1) n (stopPoint i) :=
  ⟨(stop_stage i n).u,(stop_stage i n).v,fun j hj =>
    (stop_stage i n).lower j ⟨by omega,hj.2⟩⟩

theorem stop_radius (i : Fin 5) : radius (stopPoint i) i = 1/100 := by
  rw [radius,stopPoint,TestSpheres.stop_radius,Real.sqrt_sq (by norm_num)]

theorem active_next (h : i ≠ j) : Active i.val n j ↔ Active (i.val+1) n j := by
  unfold Active
  omega

theorem same_radii (i : Fin 5) (n : ℕ) :
    radii i.val n (stopPoint i) = radii (i.val+1) n (stopPoint i) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [radii,stop_radius]
  simp only [radii,active_next h]

theorem retract_start (hi : i.val < n) : retract i n 0 = weights i.val n := by
  funext j
  by_cases h : i = j
  · subst j
    simp [retract,weights,Active,hi]
  simp [retract,h]

theorem retract_end (i : Fin 5) (n : ℕ) : retract i n 1 = weights (i.val+1) n := by
  funext j
  by_cases h : i = j
  · subst j
    simp [retract,weights,Active]
  simp only [retract,if_neg h,weights,active_next h]

theorem retract_smooth (i : Fin 5) (n : ℕ) (j : Fin 5) :
    ContDiff ℝ ∞ (fun t => retract i n t j) := by
  by_cases h : i = j
  · simpa only [retract,if_pos h] using
      (show ContDiff ℝ ∞ (fun t => 1-ramp t) from contDiff_const.sub ramp_smooth)
  simp only [retract,if_neg h]
  exact contDiff_const

theorem retract_config (i : Fin 5) (n : ℕ) (t : ℝ) :
    Config (stopPoint i) (radii (i.val+1) n (stopPoint i)) (retract i n t) := by
  have hc := (stop_next i n).config
  refine ⟨hc.u,hc.v,fun j => ?_⟩
  by_cases h : i = j
  · subst j
    have ht := ramp_range t
    refine ⟨(hc.shapes i).radius,?_,.inr ?_⟩
    · rw [retract,if_pos rfl]
      exact ⟨by linarith,by linarith⟩
    · simp [radii,stop_radius]
  have he : retract i n t j = weights (i.val+1) n j := by
    simp only [retract,if_neg h,weights,active_next h]
  rw [he]
  exact hc.shapes j

theorem shrink_neg (hq : q.1 < 0) (hp : p.1 < 0) (t : ℝ) : (shrink q p t).1 < 0 := by
  have ht := ramp_range t
  dsimp [shrink]
  rcases ht.1.eq_or_lt with hz|ht'
  · rw [← hz,zero_mul,add_zero]; exact hq
  linarith [mul_neg_of_pos_of_neg ht' hp,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hq.le]

theorem shrink_stage (hq : Stage m n q) (hp : Stage m n p) (hv : q.2 = 0) (hw : p.2 = 0)
    (t : ℝ) : Stage m n (shrink q p t) := by
  have ht := ramp_range t
  refine ⟨?_,by norm_num [shrink],fun j hj => ?_⟩
  · dsimp [shrink]
    linarith [mul_le_mul_of_nonneg_left hq.u (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hp.u ht.1]
  have a := hq.lower j hj
  have b := hp.lower j hj
  simp only [radiusSq,hv,hw,shrink,zero_mul,add_zero] at a b ⊢
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left b ht.1]

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)

theorem decrease (hf : SphereQ.Good u f) (hq : Stage m n q) (hp : Stage m n p)
    (hv : q.2 = 0) (hw : p.2 = 0) (ha : q.1 < 0) (hb : p.1 < 0) (b : Signs) :
    SphereQ.Joined u (W.slice m n q b) (W.slice m n p b) := by
  have h := W.negative_run hf (shrink_smooth q p) (shrink_stage hq hp hv hw)
    b (fun _ => rfl) (shrink_neg ha hb)
  exact ⟨_,h,by rw [run,shrink_zero p hv],by rw [run,shrink_one q hw]⟩

theorem take_off (hf : SphereQ.Good u f) (hi : i.val < n) (b : Signs) :
    SphereQ.Joined u (W.slice i.val n (stopPoint i) b) (W.slice (i.val+1) n (stopPoint i) b) := by
  have h := W.negative_allowed hf
    (R := fun _ => radii (i.val+1) n (stopPoint i)) (s := retract i n)
    (q := fun _ => stopPoint i) (fun _ => contDiff_const) (retract_smooth i n)
    (retract_config i n) b (fun _ => rfl) (fun _ => stop_negative i)
  exact ⟨_,h,by rw [family,retract_start hi,slice,same_radii],by rw [family,retract_end,slice]⟩

theorem remove_all (hf : SphereQ.Good u f) (hn : n ≤ 5) (hm : m ≤ n)
    (hq : Stage m n q) (hv : q.2 = 0) (ha : q.1 < 0) (b : Signs) :
    SphereQ.Joined u (W.slice m n q b) f := by
  induction hm using Nat.decreasingInduction generalizing q with
  | self =>
    rw [W.empty]
    exact SphereQ.Joined.refl hf
  | of_succ m hlt ih =>
    let i : Fin 5 := ⟨m,by omega⟩
    have hd := W.decrease hf hq (stop_stage i n) hv rfl ha (stop_negative i) b
    exact hd.trans ((W.take_off hf (show i.val < n from hlt) b).trans
      (ih (stop_next i n) rfl (stop_negative i)))

end Window
end Mount
