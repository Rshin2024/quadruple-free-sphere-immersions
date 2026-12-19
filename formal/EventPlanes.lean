import EventAmbient
import EventIsolation

/-!
# Signed unit normals and the original planes of the comparison movie

The time change is chosen so that the moving fourth plane has precisely
the level used by ChartMovie.baseline. The full labelled fibres of the
straightened immersion agree locally with these planes.
-/

noncomputable section
open Set Filter MarkedDisks ChartMovie.Pasting
open scoped ContDiff Topology RealInnerProductSpace
namespace ChartMovie.Crossing

variable {G : World → Levels} {χ ψ : World → Pt} {ε a : Fin 3 → ℝ} {σ : ℝ}

/-- The unit direction of the moving fourth plane before coorientation. -/
def direction (a : Fin 3 → ℝ) := MarkedFrame.ν a 0

def asVector (X : Pt) := MarkedRound.vector X.1 X.2.1 X.2.2

theorem direction_unit (ha : signOK a) : ‖direction a‖ = 1 :=
  MarkedFrame.unit ha 0

theorem direction_coord (ha : signOK a) (i : Fin 3) :
    direction a i = a i / Real.sqrt 3 := by
  change MarkedBendBridge.dir a 0 i = _
  rw [MarkedBendBridge.dir_initial ha]
  simp [div_eq_inv_mul]

theorem normalized_height (ha : signOK a) (X : Pt) :
    MarkedLabels.height a X = Real.sqrt 3 * ⟪asVector X, direction a⟫ :=
  MarkedBendBridge.signed_projection ha (asVector X)

/-- Unit normal pointing to the positive side of the fourth trace. -/
def fourthNormal (a : Fin 3 → ℝ) (σ : ℝ) := (-σ) • direction a

theorem fourth_unit (ha : signOK a) (hσ : IsSign σ) : ‖fourthNormal a σ‖ = 1 := by
  rw [fourthNormal, norm_smul,direction_unit ha]
  rcases hσ with rfl|rfl <;> norm_num

theorem NormalForm.unit_equations (h : NormalForm G χ ε a σ) (hε : signOK ε) :
    ∀ᶠ w in 𝓝 0,
      (∀ i : Fin 3, (axis i (χ w) = 0 ↔ G w i.castSucc = 0) ∧
        (0 < axis i (χ w) ↔ 0 < ε i * G w i.castSucc)) ∧
      (⟪asVector (χ w), direction a⟫ = w.1 / Real.sqrt 3 ↔ G w 3 = 0) ∧
      SameSide (⟪asVector (χ w), fourthNormal a σ⟫ + σ * (w.1 / Real.sqrt 3)) (G w 3) := by
  filter_upwards [h.planes] with w hw
  have hd : 0 < Real.sqrt 3 := by positivity
  have hm := hw.2.scale (Real.sqrt 3)⁻¹
  rw [normalized_height h.signs] at hm
  have he : (Real.sqrt 3)⁻¹ * (σ * (w.1 - Real.sqrt 3 * ⟪asVector (χ w), direction a⟫)) =
      ⟪asVector (χ w), fourthNormal a σ⟫ + σ * (w.1 / Real.sqrt 3) := by
    rw [fourthNormal,real_inner_smul_right]
    field_simp
    ring
  rw [he] at hm
  obtain ⟨r,hr,hr'⟩ := hm
  refine ⟨?_,?_,⟨r / Real.sqrt 3, div_pos hr hd, by rw [hr']; field_simp⟩⟩
  · intro i
    have hp := (hw.1 i).scale (ε i)
    rw [← mul_assoc,IsSign.sq (hε i),one_mul] at hp
    exact ⟨by simpa [IsSign.ne (hε i)] using (hw.1 i).eq_zero, hp.pos⟩
  · rw [← hw.2.eq_zero, mul_eq_zero, or_iff_right h.fourth.ne, sub_eq_zero,
      normalized_height h.signs, eq_div_iff hd.ne', mul_comm, eq_comm]

/-- The origin of the straightened chart lies on the designated side
of sheet four at positive physical times. -/
theorem NormalForm.later (h : NormalForm G χ ε a σ) (ha : Ambient χ ψ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < σ * G (t,ψ (t,0)) 3 := by
  have hz : ψ (0,0) = 0 := by
    have he := ha.left 0 0
    rw [Prod.mk_zero_zero,h.zero] at he
    exact he
  have ht : Tendsto (fun t : ℝ => (t,ψ (t,0))) (𝓝 0) (𝓝 (0 : World)) := by
    have hct : Continuous (fun t : ℝ => (t,ψ (t,0))) :=
      continuous_id.prodMk (ha.inv_smooth.continuous.comp (continuous_id.prodMk continuous_const))
    have ht' := hct.tendsto (0 : ℝ)
    change Tendsto _ _ (𝓝 (0,ψ (0,0))) at ht'
    rw [hz,Prod.mk_zero_zero] at ht'
    exact ht'
  filter_upwards [ht.eventually h.planes] with t hw
  intro ht'
  have hpos := hw.2.scale σ
  rw [← mul_assoc,h.fourth.sq,one_mul] at hpos
  apply hpos.pos.mp
  simp [ha.right,MarkedLabels.height,ht']

def eventTime (L t : ℝ) := rimQ L t * Real.sqrt 3

theorem time_smooth (L : ℝ) : ContDiff ℝ ∞ (eventTime L) := by
  have hb : ContDiff ℝ ∞ bypassTime :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact (contDiff_const.mul ((contDiff_const.mul hb).sub contDiff_const)).mul contDiff_const

theorem eventTime_bound {L : ℝ} (hL : 0 < L) (t : ℝ) :
    |eventTime L t| ≤ 20*L*Real.sqrt 3 := by
  have hb : bypassTime t ∈ Icc (0 : ℝ) 1 := unit_step _
  rw [eventTime,abs_mul,abs_of_pos (show 0 < Real.sqrt 3 by positivity)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold rimQ
  exact abs_le.mpr ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

theorem original_plane (i : Fin 3) (X : Pt) :
    axis i X = 0 ↔ ∃ p : Plane, original i p = X := by
  constructor
  · intro h
    rcases X with ⟨x,y,z⟩
    fin_cases i
    · change x = 0 at h
      exact ⟨WithLp.toLp 2 ![y,z], by rw [h]; rfl⟩
    · change y = 0 at h
      exact ⟨WithLp.toLp 2 ![x,z], by rw [h]; rfl⟩
    · change z = 0 at h
      exact ⟨WithLp.toLp 2 ![x,y], by rw [h]; rfl⟩
  · rintro ⟨p,rfl⟩
    fin_cases i <;> rfl

theorem baseline_unique (ha : signOK a) {L t : ℝ} {p q : Planes}
    (hl : label p = label q) (he : baseline a L t p = baseline a L t q) : p = q := by
  rcases p with ⟨i,p⟩ | p <;> rcases q with ⟨j,q⟩ | q
  · have hij := Fin.castSucc_injective 3 (show i.castSucc = j.castSucc from hl)
    subst j
    change original i p = original i q at he
    have h : frame i (p,0) = frame i (q,0) := by
      change place i (-0) (p 0) (p 1) = place i (-0) (q 0) (q 1)
      rw [neg_zero]
      exact he
    rw [(Prod.mk.inj (frame_injective i h)).1]
  · exact (Fin.castSucc_ne_last i hl).elim
  · exact (Fin.castSucc_ne_last j hl.symm).elim
  · have h := flatChart_injective ha (FourDisk.coords_injective he)
    exact congrArg Sum.inr (congrArg Prod.fst h)

def ModelPlane (a : Fin 3 → ℝ) (L t : ℝ) (X : Pt) (i : Fin 4) : Prop :=
  ∃ p : Planes, label p = i ∧ baseline a L t p = X

theorem model_first (a : Fin 3 → ℝ) (L t : ℝ) (X : Pt) (i : Fin 3) :
    ModelPlane a L t X i.castSucc ↔ axis i X = 0 := by
  rw [original_plane]
  constructor
  · rintro ⟨⟨k,p⟩|p,hk,hp⟩
    · have he := Fin.castSucc_injective 3 (show k.castSucc = i.castSucc from hk)
      subst k
      exact ⟨p,hp⟩
    · exact (Fin.castSucc_ne_last i hk.symm).elim
  · rintro ⟨p,hp⟩
    exact ⟨.inl (i,p),rfl,hp⟩

theorem model_fourth (ha : signOK a) (L t : ℝ) (X : Pt) :
    ModelPlane a L t X 3 ↔ MarkedLabels.height a X = eventTime L t := by
  rw [eventTime,flat_height ha]
  constructor
  · rintro ⟨⟨i,p⟩|p,hk,hp⟩
    · exact (Fin.castSucc_ne_last i hk).elim
    · exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨.inr p,rfl,hp⟩

theorem model_iff (ha : signOK a) (hε : signOK ε) (hσ : IsSign σ) {L t : ℝ} {x : Pt}
    (h : Equations G χ ε a σ (eventTime L t,x)) (i : Fin 4) :
    ModelPlane a L t (χ (eventTime L t,x)) i ↔ G (eventTime L t,x) i = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ModelPlane _ _ _ _ 3 ↔ G _ 3 = 0
    rw [← h.2.eq_zero,mul_eq_zero,or_iff_right hσ.ne,sub_eq_zero]
    exact (model_fourth ha _ _ _).trans eq_comm
  · rw [model_first,← (h.1 j).eq_zero,mul_eq_zero,or_iff_right (IsSign.ne (hε j))]

end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.NormalForm.unit_equations
#print axioms ChartMovie.Crossing.model_iff
