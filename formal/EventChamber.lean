import EventRegion

/-!
# A path of centres in the prescribed octant

On a positive-time interval with lower endpoint √3 b, any fixed diagonal
point with coordinate d in (0,b/4) gives an interior path. The proof
retains all four coorientation signs, excludes every original preimage,
and gives a uniform physical ball around the path in any prescribed
neighbourhood of the event.
-/

noncomputable section
open Set Filter Metric MarkedDisks ChartMovie.Pasting
open scoped ContDiff Topology
namespace ChartMovie.Crossing

theorem diagonal_bounds {a : Fin 3 → ℝ} (ha : signOK a) {d : ℝ} (hd : 0 < d)
    {X : Pt} (hx : normSq (X - pole d) ≤ (d/2)^2) :
    (∀ i, 0 < axis i X) ∧ MarkedLabels.height a X ≤ 9*d/2 ∧ ‖X‖ ≤ 3*d/2 := by
  have hh := norm_of_normSq (half_pos hd).le hx
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,pole,Prod.fst_sub,Prod.snd_sub] at hh
  have h₀ : X.1 ∈ Icc (d/2) (3*d/2) := ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
  have h₁ : X.2.1 ∈ Icc (d/2) (3*d/2) := ⟨by linarith [hh.2.1.1],by linarith [hh.2.1.2]⟩
  have h₂ : X.2.2 ∈ Icc (d/2) (3*d/2) := ⟨by linarith [hh.2.2.1],by linarith [hh.2.2.2]⟩
  have hm (i : Fin 3) (x : ℝ) (h : x ∈ Icc (d/2) (3*d/2)) : a i*x ≤ 3*d/2 := by
    rcases ha i with he | he <;> rw [he] <;> linarith [h.1,h.2]
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact (half_pos hd).trans_le h₀.1
    · exact (half_pos hd).trans_le h₁.1
    · exact (half_pos hd).trans_le h₂.1
  · unfold MarkedLabels.height
    linarith [hm 0 _ h₀,hm 1 _ h₁,hm 2 _ h₂]
  · simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    exact ⟨⟨by linarith [h₀.1],h₀.2⟩,⟨by linarith [h₁.1],h₁.2⟩,by linarith [h₂.1],h₂.2⟩

variable {S : Type*} [TopologicalSpace S] {f : ℝ → S → Pt}
  {φ : Fin 4 → Plane → S} {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

namespace Model
variable (M : Model f φ A ε)

/-- The chamber condition in physical coordinates, with signs indexed
by the original labels. -/
def InteriorPoint (w : World) : Prop :=
  (∀ x, f w.1 x ≠ w.2) ∧ (∀ i : Fin 3, 0 < ε i * M.G w i.castSucc) ∧
    0 < M.σ * M.G w 3

theorem interior_near :
    ∀ᶠ w in 𝓝 (0 : World), (∀ i, 0 < axis i w.2) → MarkedLabels.height M.a w.2 < w.1 →
      M.InteriorPoint (liftSpace M.ψ w) := by
  filter_upwards [M.plane_fibres,M.inverse_tends.eventually M.equations,
    M.inverse_tends.eventually M.normal.planes] with w hf he hn
  intro hp hl
  have hit : M.χ (liftSpace M.ψ w) = w.2 := M.ambient.right _ _
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hf.1 x hx
    have hz := (hf.2 i).iff.mpr ⟨x,hi,hx⟩
    have hh (k) : ¬levelZero M.a w k := by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · exact fun h => hl.ne ((level_last M.a w).mp h)
      · exact fun h => (hp j).ne' ((level_first M.a w j).mp h)
    exact hh i hz
  · intro i
    obtain ⟨j,rfl⟩ := M.p.surjective i
    exact (he.1 j).2.mp (by rw [hit]; exact hp j)
  · have hh := hn.2.scale M.σ
    change SameSide (M.σ * (M.σ * ((liftSpace M.ψ w).1 -
      MarkedLabels.height M.a (M.χ (liftSpace M.ψ w)))))
      (M.σ * M.G (liftSpace M.ψ w) (M.q 3)) at hh
    rw [← mul_assoc,M.fourth_sign.sq,one_mul,M.order.last,hit] at hh
    exact hh.pos.mp (sub_pos.mpr hl)

/-- A single positive diagonal distance works throughout the chosen
interval of physical time. -/
theorem diagonal_tube {W : Set Pt} (hW : W ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ b d, 0 < d → d < b/4 →
      ∀ t ∈ Icc (Real.sqrt 3*b) r, ∀ X, normSq (X - pole d) ≤ (d/2)^2 →
        M.ψ (t,X) ∈ W ∧ M.InteriorPoint (t,M.ψ (t,X)) := by
  have hw : ∀ᶠ w in 𝓝 (0 : World), M.ψ w ∈ W := by
    apply M.ambient.inv_smooth.continuous.continuousAt.eventually_mem
    rwa [M.inverse_zero]
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hw.and M.interior_near)
  refine ⟨R/2,half_pos hR,?_⟩
  intro b d hd hdb t ht X hx
  have hb : 0 < b := by linarith
  have hs : 3/2 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht' : 6*d < t := by nlinarith [ht.1,mul_lt_mul_of_pos_right hs hb]
  obtain ⟨hpos,hheight,hbound⟩ := diagonal_bounds M.signs_ok hd hx
  have hm : (t,X) ∈ ball (0 : World) R := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_lt]
    exact ⟨⟨by linarith,by linarith [ht.2]⟩,by linarith [ht.2]⟩
  have hv := hsub hm
  exact ⟨hv.1,hv.2 hpos (hheight.trans_lt (by change 9*d/2 < t; linarith))⟩

def centerPath (d t : ℝ) : Pt := M.ψ (t,pole d)

theorem center_smooth (d : ℝ) : ContDiff ℝ ∞ (M.centerPath d) :=
  M.ambient.inv_smooth.comp (f := fun t => (t,pole d)) (contDiff_id.prodMk contDiff_const)

/-- A uniform round ball in the original spatial coordinates, obtained
by compactness of the time interval, with no assertion that the inverse
chart maps round balls to round balls. -/
theorem physical_tube {W : Set Pt} (hW : W ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ b d, 0 < d → d < b/4 → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t ∈ Icc (Real.sqrt 3*b) r, ∀ Y, normSq (Y - M.centerPath d t) ≤ ρ^2 →
        Y ∈ W ∧ M.InteriorPoint (t,Y) := by
  obtain ⟨r,hr,h⟩ := M.diagonal_tube hW
  refine ⟨r,hr,?_⟩
  intro b d hd hdb
  let J := Icc (Real.sqrt 3*b) r
  let E := fun z : Pt × ℝ => normSq (M.χ (z.2,z.1 + M.centerPath d z.2) - pole d)
  have hc : Continuous E :=
    ns_cont.comp ((M.ambient.smooth.continuous.comp
      (continuous_snd.prodMk (continuous_fst.add
        ((M.center_smooth d).continuous.comp continuous_snd)))).sub continuous_const)
  have hsmall : ∀ᶠ u in 𝓝 (0 : Pt), ∀ t ∈ J, E (u,t) < (d/2)^2 := by
    apply (isCompact_Icc (a := Real.sqrt 3*b) (b := r)).eventually_forall_of_forall_eventually
    intro t _
    have hzero : E (0,t) = 0 := by simp [E,centerPath,M.ambient.right,normSq]
    exact (hc.tendsto (0,t)).eventually (gt_mem_nhds (hzero.trans_lt (by positivity)))
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨R/2,half_pos hR,?_⟩
  intro t ht Y hY
  have hm : Y - M.centerPath d t ∈ ball (0 : Pt) R := by
    rw [mem_ball_zero_iff]
    exact (norm_of_normSq (half_pos hR).le hY).trans_lt (half_lt_self hR)
  have hb := hR' hm t ht
  change normSq (M.χ (t,Y - M.centerPath d t + M.centerPath d t) - pole d) < _ at hb
  rw [sub_add_cancel] at hb
  have hres := h b d hd hdb t ht _ hb.le
  rwa [M.ambient.left] at hres

end Model
end ChartMovie.Crossing
end
#print axioms ChartMovie.Crossing.Model.physical_tube
