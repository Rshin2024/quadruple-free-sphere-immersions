import ConvertAxes

/-!
# Clearance and compatibility with the old immersion

In the event cylinder the triple locus of the original immersion is
known exactly. Its four points have radius zero or 20√3 L. The axes
avoid these radii and are mutually disjoint off the centre. This gives
all three routing conditions without a further generic perturbation.
-/

noncomputable section
open Set Filter Function Metric ChartMovie MarkedDisks
open ChartMovie.Crossing (Covered ModelPlane model_first model_fourth diagonal_bounds
  levelZero level_first level_last level_three triplePositions)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J)
open Attachments (Stations)

variable {a : Fin 3 → ℝ} {L : ℝ} {F : Movie} {U : J → Set S}

theorem near_pole {X : Y} (hx : normSq (X-pole L) ≤ (L/12)^2) :
    normSq X ≤ (60*L)^2 := by
  simp only [normSq,pole,Prod.fst_sub,Prod.snd_sub] at hx ⊢
  nlinarith [sq_nonneg (X.1-2*L),sq_nonneg (X.2.1-2*L),sq_nonneg (X.2.2-2*L),
    sq_nonneg L]

theorem reserved_small {X : Y} (hx : normSq X ≤ (L/12)^2) :
    normSq (pole L+X) ≤ (60*L)^2 :=
  near_pole (by rw [add_sub_cancel_left]; exact hx)

theorem old_clear (h : Covered F U a L) (x : S) :
    (L/12)^2 < normSq (F 2 x - pole L) := by
  have hL := h.positive
  by_contra! hx
  have hh := h.fibres 2 (F 2 x) (near_pole hx)
  obtain ⟨i,hi⟩ := hh.1 x rfl
  have hm : ModelPlane a L 2 (F 2 x) i := (hh.2 i).iff.mpr ⟨x,hi,rfl⟩
  obtain ⟨hpos,hsize,_⟩ := diagonal_bounds h.signs hL
    (hx.trans (by nlinarith [sq_nonneg L] : (L/12)^2 ≤ (L/2)^2))
  revert hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro he
    have hh' := (model_fourth h.signs  L 2 (F 2 x)).mp he
    rw [right_clock,window] at hh'
    have hs : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith
  · intro he
    exact (hpos j).ne' ((model_first _ _ _ _ _).mp he)

theorem old_triples (h : Covered F U a L) {X : Y}
    (hx : normSq X ≤ (60*L)^2) (ht : MarkedRound.ThreeAt (F 2) X) :
    X ∈ triplePositions a (window L) := by
  have hf := h.fibres 2 X hx
  have he : ModelPlane a L 2 X = levelZero a (window L,X) := by
    funext i
    apply propext
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ModelPlane a L 2 X 3 ↔ levelZero _ _ 3
      rw [model_fourth h.signs,right_clock,level_last]
    · rw [model_first,level_first]
  have hh := (hf.three h.patches).mp ht
  rw [he] at hh
  exact (level_three h.signs _).mp hh

theorem triple_norm (ha : signOK a) (L : ℝ) {X : Y}
    (hx : X ∈ triplePositions a (window L)) : normSq X = 0 ∨ normSq X = (20*L)^2 * 3 := by
  have hs (i : Fin 3) : (window L * a i)^2 = (20*L)^2 * 3 := by
    rw [mul_pow,show a i ^ 2 = 1 by rw [sq]; exact Crossing.IsSign.sq (ha i),mul_one,
      window,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rcases hx with rfl|rfl|rfl|h
  · exact .inl (by simp [normSq])
  · exact .inr (by simp [normSq,hs])
  · exact .inr (by simp [normSq,hs])
  · rw [mem_singleton_iff] at h
    subst X
    exact .inr (by simp [normSq,hs])

theorem local_compatible (h : Covered F U a L) :
    Routing.Compatible (F 2) (localAxis a L) := by
  have hi := axis_injective h.signs h.positive
  refine ⟨?_,fun _ _ _ hne he _ => hne (hi he.symm),
    fun _ _ _ hne _ _ he _ => hne (hi he.symm)⟩
  intro z x y v hxy hxv hyv hx hy hv
  have ht : MarkedRound.ThreeAt (F 2) (localAxis a L z) := by
    refine ⟨![x,y,v],?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hxy,hxv,hyv,hxy.symm,hxv.symm,hyv.symm]
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hv
  obtain ⟨h₀,h₁⟩ : 0 < normSq (localAxis a L z) ∧ normSq (localAxis a L z) ≤ (20*L)^2 :=
    core_bounds h.signs h.positive _ z.property
  have he := old_triples h (h₁.trans (by nlinarith [sq_nonneg L])) ht
  rcases triple_norm h.signs L he with hzero|hfar
  · exact h₀.ne' hzero
  · nlinarith [sq_pos_of_pos h.positive]

theorem compatible_map {B D : Type} {f : B → Y} {g : D → Y} (h : Routing.Compatible f g)
    {e : Y → Y} (he : Injective e) : Routing.Compatible (e ∘ f) (e ∘ g) :=
  ⟨fun z x y v hxy hxv hyv hx hy hv => h.one z x y v hxy hxv hyv (he hx) (he hy) (he hv),
    fun z w x hzw hz hx => h.two z w x hzw (he hz) (he hx),
    fun z w v hzw hzv hwv h₁ h₂ => h.three z w v hzw hzv hwv (he h₁) (he h₂)⟩

end SphereQ.Convert
end
#print axioms SphereQ.Convert.local_compatible
