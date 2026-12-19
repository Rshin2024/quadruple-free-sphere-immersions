import TestPacket

/-!
# The auxiliary omission test agrees with the normalized bubble sign

Move the eligible label to position four and reverse time toward the
departure slice. In the common event chart the nearby retained triple
has three zero coordinates. The sign of the fourth defining equation
there therefore determines the sign in the normal form.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing
open scoped ContDiff

variable {I : Four} {k : Fin 4} {s : Bool} {X : Pt} {γ : ℝ → Param}
  {o : Fin 4 → ℝ} {a ε : Fin 3 → ℝ} {σ : ℝ} {χ : World → Pt}
  {e : Equiv.Perm (Fin 4)}

def retainedSigns (o : Fin 4 → ℝ) (j : Fin 3) := o j.castSucc

theorem retainedSigns_ok (ho : ∀ j, IsSign (o j)) : ChartMovie.signOK (retainedSigns o) :=
  fun _ => ho _

theorem affine_departure (ha : affineAt γ 0 (-velocity s)) (hx : (γ 0).1 = disc I (γ 0).2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), departure s I (γ t) := by
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds] with t ht he
  change 0 < t at ht
  rw [he,hx]
  cases s <;> simp [departure,gap,velocity,ht]

theorem axis_vanish {x : Pt} (h : ∀ i, ChartMovie.Crossing.axis i x = 0) : x = 0 :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

private theorem sign_match {u v b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hb : IsSign b) (hc : IsSign c) (he : SameSide (b*u) (c*v)) : b = c := by
  have hp := he.pos
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · rfl
  · have hn := hp.mpr (by linarith)
    linarith
  · have hn := hp.mp (by linarith)
    linarith
  · rfl

theorem bubble_sign (hc : ContDiff ℝ ∞ γ) (ha : affineAt γ 0 (-velocity s))
    (hI : StrictMono I) (hX : quadruple I (γ 0) X)
    (hr : ∀ t, TripleChart I k (γ t)) (he : e 3 = k)
    (hk : eligible s k) (ho : ∀ j, IsSign (o j)) (hε : ChartMovie.signOK ε)
    (hn : NormalForm (levels γ 0 X (I ∘ e) o) χ ε a σ) : σ = o 3 := by
  obtain ⟨hx,hu⟩ := (quadruple_iff hI.injective (γ 0) X).mp hX
  have h0 : nearPoint I k (γ 0) = X := ((hr 0).near_curve hu).trans hx.symm
  let w : ℝ → World := fun t => (t,nearPoint I k (γ t) - X)
  have hp : ContinuousAt (nearPoint I k) (γ 0) :=
    (branch_smooth (hr 0).rad_pos true).continuousAt
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by
    have hw : ContinuousAt w 0 :=
      continuousAt_id.prodMk ((hp.comp hc.continuous.continuousAt).sub continuousAt_const)
    have hw0 : w 0 = 0 := by simp [w,h0]
    simpa only [hw0] using hw.tendsto
  have hwin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ departure s I (γ t) ∧
      Equations (levels γ 0 X (I ∘ e) o) χ ε a σ (w t) :=
    eventually_mem_nhdsWithin.and ((affine_departure ha hu).and
      ((ht.eventually hn.planes).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,ht',hs,hw,hw'⟩ := hwin.exists
  have hlevel (j : Fin 4) : levels γ 0 X (I ∘ e) o (w t) j =
      o j * residual (γ t) (nearPoint I k (γ t)) (I (e j)) := by
    simp [levels,w]
  have hz : χ (w t) = 0 := by
    apply axis_vanish
    intro j
    apply (mul_eq_zero.mp ((hw j).eq_zero.mpr ?_)).resolve_left (IsSign.ne (hε j))
    have hj : e j.castSucc ≠ k := by
      rw [← he]
      exact e.injective.ne (Fin.castSucc_ne_last j)
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hj
    rw [hlevel,← hl,show residual (γ t) (nearPoint I k (γ t)) (I (k.succAbove l)) = 0 from
      branch_triple (hr t).rad_pos.le true l,mul_zero]
  have hex := ((hr t).eligible_iff hI hs).mpr hk
  rw [hz,hlevel,he,show MarkedLabels.height a 0 = 0 by simp [MarkedLabels.height],sub_zero] at hw'
  exact sign_match ht' hex hn.fourth (ho 3) hw'

end TestSpheres
