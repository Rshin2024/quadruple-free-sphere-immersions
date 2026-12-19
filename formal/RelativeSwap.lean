import RelativeTwist

/-!
# Reconnecting the first two ordinary tips

The same half-turn acts on both sheets. In the inner ball the two
surfaces of revolution are exchanged pointwise after reflection of
one transverse coordinate in each of their source planes. All feet
are unchanged. The fourth sheet is left untouched everywhere.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks MarkedProfile
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Model

def mirror : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => pairVec (q 0) (-q 1)
    map_add' := by
      intro q r
      ext i
      fin_cases i <;> simp [pairVec,add_comm]
    map_smul' := by
      intro c q
      ext i
      fin_cases i <;> simp [pairVec] }

def reflect (L : ℝ) (q : Plane) := center L + mirror (q - center L)

def exchange (L : ℝ) (p : TripleSource) : TripleSource :=
  ![reflect L (p 1),reflect L (p 0),p 2]

def swapped (L η : ℝ) (i : Fin 3) : Plane → Pt :=
  if i = 2 then tips L η i else twist L π ∘ tips L η i

theorem mirror_zero (q : Plane) : mirror q 0 = q 0 := rfl
theorem mirror_one (q : Plane) : mirror q 1 = -q 1 := rfl

theorem mirror_basis : mirror (basis 0) = basis 0 ∧ mirror (basis 1) = -basis 1 := by
  constructor <;> ext i <;> fin_cases i <;> simp [mirror_zero,mirror_one,basis]

theorem mirror_norm (q : Plane) : ‖mirror q‖ = ‖q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [plane_norm,plane_norm,mirror_zero,mirror_one,neg_sq]

theorem reflect_deriv (L : ℝ) (q : Plane) : HasFDerivAt (reflect L) mirror q :=
  (mirror.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const (center L))).const_add (center L)

theorem reflect_inverse (L : ℝ) (q : Plane) : reflect L (reflect L q) = q := by
  simp only [reflect,add_sub_cancel_left]
  have he : mirror (mirror (q - center L)) = q - center L := by
    ext i; fin_cases i <;> simp [mirror_zero,mirror_one]
  rw [he,add_sub_cancel]

theorem exchange_inverse (L : ℝ) (p : TripleSource) : exchange L (exchange L p) = p := by
  funext i; fin_cases i <;> simp [exchange,reflect_inverse]

theorem half_radius (L : ℝ) (x : Pt) :
    normSq (halfTurn L x - pole L) = normSq (x - pole L) := by
  simp [normSq,pole,halfTurn]
  ring

theorem exchange_first (L η : ℝ) (q : Plane) :
    halfTurn L (tips L η 0 q) = tips L η 1 (reflect L q) := by
  rw [tips,tips,disk_place,disk_place]
  simp [halfTurn,reflect,place,revolve,mirror_norm,mirror_zero,mirror_one,-map_sub]
  ring

theorem exchange_second (L η : ℝ) (q : Plane) :
    halfTurn L (tips L η 1 q) = tips L η 0 (reflect L q) := by
  rw [tips,tips,disk_place,disk_place]
  simp [halfTurn,reflect,place,revolve,mirror_norm,mirror_zero,mirror_one,-map_sub]
  ring

variable {L η : ℝ} {i : Fin 3} {p : TripleSource} {q : Plane} {x : Pt}

theorem swapped_radius (L η : ℝ) (i) (q : Plane) :
    normSq (swapped L η i q - pole L) = normSq (tips L η i q - pole L) := by
  unfold swapped
  split
  · rfl
  · exact twist_radius _ _ _

theorem swapped_regular (hL : 0 < L) (he : widthOK L η) (i : Fin 3) :
    ContDiff ℝ ∞ (swapped L η i) ∧ Injective (swapped L η i) ∧
      ∀ q, Injective (fderiv ℝ (swapped L η i) q) := by
  obtain ⟨hs,hr⟩ := tips_regular hL he i
  have hi := tips_inj hL he i
  unfold swapped
  split
  · exact ⟨hs,hi,hr⟩
  refine ⟨(twist_slice _ _).comp hs,(twist_inj _ _).comp hi,?_⟩
  intro q
  rw [fderiv_comp _ ((twist_slice L π).differentiable (by simp) _) (hs.differentiable (by simp) _)]
  exact (twist_rank _ _ _).comp (hr q)

theorem swapped_inside (hL : 0 < L) (he : widthOK L η) (i) (q : Plane) :
    swapped L η i q ∈ sphereBall (60*L) ↔ q ∈ footprint (60*L) 0 := by
  rw [← tips_inside hL he i,swapped]
  split
  · rfl
  · exact twist_ball hL _ _

theorem swapped_outer (hL : 0 < L) (i : Fin 3)
    (hx : (3*L/5)^2 ≤ normSq (tips L η i q - pole L)) :
    swapped L η i q = tips L η i q := by
  rw [swapped]
  split
  · rfl
  exact twist_outer hL _ hx

theorem swapped_collar (hL : 0 < L) (he : widthOK L η) (i : Fin 3) (hq : 2*L ≤ ‖q‖) :
    swapped L η i q = original i q := by
  have hm : tips L η i q = original i q := by
    by_contra hn
    exact (tips_support hL he i q hn).1.not_ge hq
  refine (swapped_outer hL i ?_).trans hm
  rw [hm]
  unfold normSq original pole
  fin_cases i <;> simp [place] <;>
    linarith [sq_nonneg (q 0-L),sq_nonneg (q 1-L),sq_pos_of_pos hL]

theorem swap_inner {y : Pt} (hL : 0 < L) (h : inside L (twist L π y) ∨ inside L (halfTurn L y)) :
    twist L π y = halfTurn L y := by
  unfold inside at h
  rw [twist_radius,half_radius] at h
  exact twist_inner hL ((h.elim id id).trans (by linarith [sq_nonneg L]))

theorem exchanged_hit (hL : 0 < L) (hx : inside L x) (p : TripleSource) :
    Hit (swapped L η) p x ↔ Hit (tips L η) (exchange L p) x := by
  have h₀ : swapped L η 0 (p 0) = x ↔ tips L η 1 (reflect L (p 0)) = x := by
    rw [← exchange_first]
    change twist L π (tips L η 0 (p 0)) = x ↔ _
    exact ⟨fun h => (swap_inner hL (.inl (h.symm ▸ hx))).symm.trans h,
      fun h => (swap_inner hL (.inr (h.symm ▸ hx))).trans h⟩
  have h₁ : swapped L η 1 (p 1) = x ↔ tips L η 0 (reflect L (p 1)) = x := by
    rw [← exchange_second]
    change twist L π (tips L η 1 (p 1)) = x ↔ _
    exact ⟨fun h => (swap_inner hL (.inl (h.symm ▸ hx))).symm.trans h,
      fun h => (swap_inner hL (.inr (h.symm ▸ hx))).trans h⟩
  constructor
  · intro h i
    fin_cases i
    · exact h₁.mp (h 1)
    · exact h₀.mp (h 0)
    · exact h 2
  intro h i
  fin_cases i
  · exact h₀.mpr (h 1)
  · exact h₁.mpr (h 0)
  · exact h 2

theorem outside_hit (hL : 0 < L) (he : widthOK L η) (hx : ¬ inside L x)
    (h : Hit (swapped L η) p x) : Hit (tips L η) p x ∧ x = pole 0 := by
  have h₀ : twist L π (tips L η 0 (p 0)) = x := h 0
  have h₁ : twist L π (tips L η 1 (p 1)) = x := h 1
  have heq := twist_inj L π (h₁.trans h₀.symm)
  let y := tips L η 0 (p 0)
  have hy : ¬ inside L y := by
    intro hy
    apply hx
    rw [← h₀,inside,twist_radius]
    exact hy
  let D := MarkedRound.family hL (ChartMovie.fine he)
  have hy₀ : retained D 0 y := ⟨p 0,by rw [← tips_family hL he]⟩
  have hy₁ : retained D 1 y := ⟨p 1,by rw [← tips_family hL he]; exact heq⟩
  have hm := ((outside_pairs (x := y.1) (y := y.2.1) (z := y.2.2) D hy).1.mp ⟨hy₀,hy₁⟩)
  have hr : (3*L/5)^2 ≤ normSq (y - pole L) := by
    simp only [normSq,Prod.fst_sub,Prod.snd_sub,pole,hm.1,hm.2]
    linarith [sq_nonneg (y.2.2-L),sq_nonneg L]
  have hz : y = x := (twist_outer hL π hr).symm.trans h₀
  have hp : Hit (tips L η) p x := by
    intro i
    fin_cases i
    · exact hz
    · exact heq.trans hz
    · exact h 2
  have ht : x ∈ three D := by
    rw [tips_family hL he] at hp
    exact ⟨⟨p 0,hp 0⟩,⟨p 1,hp 1⟩,⟨p 2,hp 2⟩⟩
  exact ⟨hp,(outside_three D hx).mp ht⟩

end SphereQ.Relative.Model
end
