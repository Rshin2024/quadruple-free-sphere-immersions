import LoopDouble

/-! # Concatenation of formal and realized paths -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


variable {A B A' B' : Family} {F G : Movie} {f g h : Map} {s : ℝ}

theorem Rel.paste (ha : Rel A A') (hb : Rel B B') (h : A 1 = B 0) :
    Rel (Loops.paste A B) (Loops.paste A' B') := by
  obtain ⟨H,hH⟩ := ha
  obtain ⟨J,hJ⟩ := hb
  let R := fun z : Params => Loops.paste (fun t => H (z.1,t)) (fun t => J (z.1,t)) z.2
  have he (u : ℝ) : H (u,1) = J (u,0) := (hH.finish u).trans (h.trans (hJ.start u).symm)
  refine ⟨R,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rcases lt_or_ge z.1.2 (5/8) with ht|ht
    · have h₁ := smooth₂_comp hH.reg (r:=fun w => (w.1,early w.2))
        (contMDiff_fst.prodMk (early_smooth.contMDiff.comp contMDiff_snd))
      apply (h₁ z).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.snd.continuousAt (x:=z)).eventually (gt_mem_nhds ht)] with w hw
      unfold R
      rw [Loops.paste_left (he w.1.1) hw]
      rfl
    have h₂ := smooth₂_comp hJ.reg (r:=fun w => (w.1,late w.2))
      (contMDiff_fst.prodMk (late_smooth.contMDiff.comp contMDiff_snd))
    apply (h₂ z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.snd.continuousAt (x:=z)).eventually
      (lt_mem_nhds (by linarith : 1/2 < z.1.2))] with w hw
    rw [show R w.1 = J (w.1.1,late w.1.2) from if_neg (not_le.mpr hw)]
    rfl
  · intro z;unfold R Loops.paste;split
    · exact hH.inj _
    · exact hJ.inj _
  · intro t
    simp only [R,Loops.paste,hH.left,hJ.left]
  · intro t
    simp only [R,Loops.paste,hH.right,hJ.right]
  · intro s; simp [R,hH.start]
  · intro s; simp [R,hJ.finish]

def breakAt (a t : ℝ) := a * early t + (1-a) * late t

theorem break_smooth (a : ℝ) : ContDiff ℝ ∞ (breakAt a) :=
  (contDiff_const.mul early_smooth).add (contDiff_const.mul late_smooth)

theorem late_low (h : s ≤ 1/2) : late s = 0 := smoothStep.of_lt (by linarith)
theorem early_high (h : 1/2 ≤ s) : early s = 1 := smoothStep.of_gt (by linarith)
theorem break_start (a : ℝ) : breakAt a 0 = 0 := by
  rw [breakAt,late_low (by norm_num)]
  simp [early,smoothStep.zero]

theorem break_end (a : ℝ) : breakAt a 1 = 1 := by
  rw [breakAt,early_high (by norm_num)]
  norm_num [late,smoothStep.one]

def part {X : Type} (A : ℝ → X) (a b t : ℝ) := A ((1-t)*a+t*b)

theorem paste_parts {X : Type} (A : ℝ → X) (a : ℝ) :
    paste (part A 0 a) (part A a 1) = A ∘ breakAt a := by
  funext t
  rw [paste,comp_apply,breakAt]
  split
  · rename_i h
    rw [late_low h,part,early]
    congr 1
    ring
  · rename_i h
    rw [early_high (not_le.mp h).le,part,late]
    congr 1
    ring

def middle (t : ℝ) := smoothStep (4*t-3/2)
def expand (t : ℝ) := (early t + middle t + late t)/3

theorem expand_smooth : ContDiff ℝ ∞ expand :=
  ((early_smooth.add (smoothStep.smooth.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).add late_smooth).div_const _

theorem expand_start : expand 0 = 0 := by
  rw [expand,late_low (by norm_num),middle,smoothStep.of_lt (by norm_num : 4*0-3/2 < (1:ℝ)/4)]
  simp [early,smoothStep.zero]

theorem expand_end : expand 1 = 1 := by
  rw [expand,early_high (by norm_num),middle,smoothStep.of_gt (by norm_num : (3:ℝ)/4 < 4*1-3/2)]
  norm_num [late,smoothStep.one]

theorem expand_eq (hf : Frozen F f g) (hg : Frozen G g h) :
    double F G ∘ expand = paste F G := by
  funext t
  have heu : early t ≤ 1 := Real.smoothTransition.le_one _
  have hml : 0 ≤ middle t := Real.smoothTransition.nonneg _
  have hmu : middle t ≤ 1 := Real.smoothTransition.le_one _
  have hll : 0 ≤ late t := Real.smoothTransition.nonneg _
  rw [comp_apply,expand,paste]
  split
  · rename_i ht
    change _ = F (early t)
    rw [late_low ht,add_zero]
    rcases lt_or_ge t (2/5) with h₁|h₁
    · have hm : middle t = 0 := smoothStep.of_lt (by linarith)
      rw [hm,add_zero,double_early hf hg (by linarith),show 3*(early t/3) = early t by ring]
    have he : early t = 1 := smoothStep.of_gt (by linarith)
    rw [he,hf.2 _ le_rfl,double]
    split
    · rw [hf.2 _ (by linarith)]
    · rw [hg.1 _ (by linarith)]
  rename_i ht
  change _ = G (late t)
  rw [early_high (not_le.mp ht).le]
  rcases lt_or_ge t (3/5) with h₁|h₁
  · have he : late t = 0 := smoothStep.of_lt (by linarith)
    rw [he,hg.1 _ le_rfl,double]
    split
    · rw [hf.2 _ (by linarith)]
    · rw [hg.1 _ (by linarith)]
  have hm : middle t = 1 := smoothStep.of_gt (by linarith)
  rw [hm,double_late hf hg (by linarith),show 3*((1+1+late t)/3)-2 = late t by ring]

theorem pasted_slopes (F G : Movie) : paste (slopes F) (slopes G) = slopes (paste F G) := by
  funext t
  simp only [paste,slopes]
  split <;> rfl

theorem Leg.paste_rel {m n : ℕ} (hf : Leg F f g m) (hg : Leg G g h n) :
    Rel (paste (slopes F) (slopes G)) (slopes (Loops.double F G)) := by
  have he : paste (slopes F) (slopes G) = slopes (Loops.double F G) ∘ expand := by
    rw [pasted_slopes,← expand_eq hf.frozen hg.frozen];rfl
  rw [he]
  exact ((actual (double_regular hf hg)).retime expand_smooth expand_start expand_end).symm

theorem Leg.concatenate {m n : ℕ} (hf : Leg F f g m) (hg : Leg G g h n)
    (ha : Rel A (slopes F)) (hb : Rel B (slopes G)) :
    Rel (paste A B) (slopes (Loops.double F G)) := by
  have he : A 1 = B 0 := by
    rw [ha.eq_finish,hb.eq_start,slopes,slopes,hf.finish,hg.start]
  exact (ha.paste hb he).trans (hf.paste_rel hg)

end SphereQ.Loops
end
