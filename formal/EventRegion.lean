import EventChart

/-!
# Exact local triple locus in physical time

The four signed coordinate equations describe actual fibres near the
origin for an entire spacetime neighbourhood. On each slice the triple
locus in the chart consists of the origin and the three signed axis
cuts, allowing all four positions to coincide at the event.
-/

noncomputable section
open Set Filter Metric MarkedDisks MarkedRound
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie.Crossing

def retainedNormal (ε : Fin 3 → ℝ) (i : Fin 3) : MarkedFrame.E :=
  EuclideanSpace.single i (ε i)

theorem retained_unit {ε : Fin 3 → ℝ} (h : signOK ε) (i : Fin 3) :
    ‖retainedNormal ε i‖ = 1 := by
  rcases h i with he|he <;> simp [retainedNormal,he]

theorem retained_projection (ε : Fin 3 → ℝ) (i : Fin 3) (X : Pt) :
    ⟪asVector X,retainedNormal ε i⟫ = ε i * axis i X := by
  rw [retainedNormal,EuclideanSpace.inner_single_right]
  fin_cases i <;> simp [asVector,vector,axis,mul_comm]

def levelZero (a : Fin 3 → ℝ) (w : World) (i : Fin 4) : Prop :=
  Fin.lastCases (motive := fun _ => Prop) (MarkedLabels.height a w.2 = w.1)
    (fun j => axis j w.2 = 0) i

theorem level_first (a : Fin 3 → ℝ) (w : World) (i : Fin 3) :
    levelZero a w i.castSucc ↔ axis i w.2 = 0 := by
  rw [levelZero,Fin.lastCases_castSucc]

theorem level_last (a : Fin 3 → ℝ) (w : World) :
    levelZero a w 3 ↔ MarkedLabels.height a w.2 = w.1 := by
  change levelZero a w (Fin.last 3) ↔ _
  rw [levelZero,Fin.lastCases_last]

def triplePositions (a : Fin 3 → ℝ) (t : ℝ) : Set Pt :=
  {0,(t*a 0,0,0),(0,t*a 1,0),(0,0,t*a 2)}

theorem level_three {a : Fin 3 → ℝ} (ha : signOK a) (w : World) :
    threeOfFour (levelZero a w) ↔ w.2 ∈ triplePositions a w.1 := by
  obtain ⟨t,x,y,z⟩ := w
  have h (i : Fin 3) (u : ℝ) : a i * u = t ↔ u = t * a i := by
    rcases ha i with he|he <;> simp [he,neg_eq_iff_eq_neg]
  have h₀ : levelZero a (t,x,y,z) 0 ↔ x = 0 := level_first a _ 0
  have h₁ : levelZero a (t,x,y,z) 1 ↔ y = 0 := level_first a _ 1
  have h₂ : levelZero a (t,x,y,z) 2 ↔ z = 0 := level_first a _ 2
  simp only [threeOfFour,h₀,h₁,h₂,level_last,triplePositions,mem_insert_iff,
    mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,hz⟩)|(⟨rfl,rfl,hx⟩|⟨rfl,rfl,hy⟩))
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨rfl,rfl,by simpa [MarkedLabels.height,h] using hz⟩))
    · exact .inr (.inl ⟨by simpa [MarkedLabels.height,h] using hx,rfl,rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl,by simpa [MarkedLabels.height,h] using hy,rfl⟩))
  · rintro (h0|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact .inl (.inl ⟨congrArg Prod.fst h0,congrArg (fun X => X.2.1) h0,
        congrArg (fun X => X.2.2) h0⟩)
    · exact .inr (.inl ⟨rfl,rfl,by simp [MarkedLabels.height,h]⟩)
    · exact .inr (.inr ⟨rfl,rfl,by simp [MarkedLabels.height,h]⟩)
    · exact .inl (.inr ⟨rfl,rfl,by simp [MarkedLabels.height,h]⟩)

theorem triple_bound {X : Pt} {t : ℝ} {a : Fin 3 → ℝ}
    (ha : signOK a) (hx : X ∈ triplePositions a t) : normSq X ≤ t^2 := by
  have h (i) : a i ^ 2 = 1 := by rw [sq]; exact IsSign.sq (ha i)
  rcases hx with rfl|rfl|rfl|hx
  · simp [normSq,sq_nonneg]
  · simp [normSq,mul_pow,h]
  · simp [normSq,mul_pow,h]
  · rw [mem_singleton_iff] at hx
    rw [hx]
    simp [normSq,mul_pow,h]

variable {S : Type*} [TopologicalSpace S] {f : ℝ → S → Pt}
  {φ : Fin 4 → Plane → S} {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

/-- Use just the fibre over w, so injectivity on each label is required
only at the given spacetime point. -/
theorem Fibres.three {U : Fin 4 → Set S} {w : World} {P : Fin 4 → Prop}
    (hf : Fibres f U w P) (hu : Patches U) :
    ThreeAt (f w.1) w.2 ↔ threeOfFour P := by
  let Z := {x : S // f w.1 x = w.2}
  let g := fun _ : Z => w.2
  choose k hk using fun x : Z => hf.1 x.val x.property
  have hi : ∀ x y, k x = k y → g x = g y → x = y := by
    intro x y he _
    exact Subtype.ext ((hf.2 (k y)).unique _ (he ▸ hk x) _ (hk y) x.property y.property)
  have hh : hits k g w.2 = P := by
    funext i
    apply propext
    rw [(hf.2 i).iff]
    constructor
    · rintro ⟨x,rfl,_⟩
      exact ⟨x.val,hk x,x.property⟩
    · rintro ⟨x,hx,he⟩
      let y : Z := ⟨x,he⟩
      exact ⟨y,hu.patch_eq (hk y) hx,rfl⟩
  rw [← hh,← three_iff k g _ hi]
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨fun i => ⟨p i,he i⟩,fun _ _ h => hp (congrArg Subtype.val h),fun _ => rfl⟩
  · rintro ⟨p,hp,_⟩
    exact ⟨fun i => (p i).val,Subtype.val_injective.comp hp,fun i => (p i).property⟩

namespace Model
variable (M : Model f φ A ε)

theorem inverse_zero : M.ψ 0 = 0 := by
  have he := M.ambient.left 0 0
  rw [Prod.mk_zero_zero,M.normal.zero,Prod.mk_zero_zero] at he
  exact he

theorem inverse_tends : Tendsto (liftSpace M.ψ) (𝓝 0) (𝓝 0) := by
  have hz : liftSpace M.ψ 0 = 0 := Prod.ext rfl M.inverse_zero
  have hc : Continuous (liftSpace M.ψ) := continuous_fst.prodMk M.ambient.inv_smooth.continuous
  simpa only [hz] using hc.tendsto 0

theorem plane_fibres :
    ∀ᶠ w in 𝓝 0, Fibres f M.U (liftSpace M.ψ w) (levelZero M.a w) := by
  filter_upwards [M.inverse_tends.eventually M.local_fibres,
    M.inverse_tends.eventually M.normal.planes] with w hw he
  refine ⟨hw.1,fun i => (hw.2 i).congr ?_⟩
  have hit : M.χ (liftSpace M.ψ w) = w.2 := M.ambient.right w.1 w.2
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change levelZero M.a w 3 ↔ M.G _ (M.q 3) = 0
    have h := he.2.eq_zero
    rw [mul_eq_zero,or_iff_right M.normal.fourth.ne,sub_eq_zero,hit] at h
    rw [level_last]
    exact eq_comm.trans h
  · rw [level_first]
    have h := (he.1 j).eq_zero
    rw [hit,mul_eq_zero,Function.comp_apply,or_iff_right (IsSign.ne (M.octant (M.p j)))] at h
    exact h

theorem local_triples :
    ∀ᶠ w : World in 𝓝 0,
      ThreeAt (f w.1) (M.ψ w) ↔ w.2 ∈ triplePositions M.a w.1 :=
  M.plane_fibres.mono fun w hw => (hw.three M.patches).trans (level_three M.signs_ok w)

/-- Throughout the closed event cylinder the three-axis cuts are all
inside the chart. This statement includes time zero. -/
theorem triples_in_ball :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ 20*L*Real.sqrt 3 →
      {X : Pt | normSq X ≤ (60*L)^2 ∧ ThreeAt (f t) (M.ψ (t,X))} = triplePositions M.a t := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp M.local_triples
  have hlt : ∀ᶠ L in 𝓝[>] (0 : ℝ), L < r/60 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < r/60))
  filter_upwards [self_mem_nhdsWithin,hlt] with L hL hl
  change 0 < L at hL
  intro t ht
  have hs : Real.sqrt 3 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have ht' : |t| ≤ 60*L := ht.trans (by nlinarith)
  have hh (X : Pt) (hx : normSq X ≤ (60*L)^2) :
      ThreeAt (f t) (M.ψ (t,X)) ↔ X ∈ triplePositions M.a t := by
    have hm : (t,X) ∈ ball (0 : World) r := by
      rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
      exact ⟨ht'.trans_lt (by linarith),
        (norm_of_normSq (by positivity : 0 ≤ 60*L) hx).trans_lt (by linarith)⟩
    exact hr' hm
  ext X
  constructor
  · rintro ⟨hx,h⟩
    exact (hh X hx).mp h
  · intro hx
    have hb := (triple_bound M.signs_ok hx).trans
      (sq_le_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < 60*L)] : |t| ≤ |60*L|))
    exact ⟨hb,(hh X hb).mpr hx⟩

end Model
end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.Model.triples_in_ball
