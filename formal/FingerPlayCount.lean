import FingerPlayRegular

/-!
# The fourfold fibre of a moving finger

The new disk is embedded, so at a fourfold fibre it contributes
exactly one preimage. The three remaining preimages belong to the
old sphere. Clearance therefore puts the coincidence at the center.
-/
noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Finger

variable {u : U} {f : Map} {A : Film} {t : ℝ} {x : S} {y : Y}

namespace Data
variable (K : Data u f)

theorem first_three (i : Fin 3) : K.four i.castSucc = K.points i := by
  fin_cases i <;> rfl

theorem new_foot : K.four (Fin.last 3) = K.foot 0 := rfl

theorem foot_differs (i : Fin 3) : K.foot 0 ≠ K.points i :=
  fun he => K.points_outside i ⟨0,K.zero_mem,he⟩

theorem distinct : Injective K.four := by
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
  · exact fun _ => rfl
  · rw [K.new_foot,K.first_three]
    exact fun he => (K.foot_differs l he).elim
  · rw [K.first_three,K.new_foot]
    exact fun he => (K.foot_differs k he.symm).elim
  · rw [K.first_three,K.first_three]
    exact fun he => congrArg Fin.castSucc (K.mark.distinct he)

theorem old_values (A : Film) (s : ℝ) (i : Fin 3) :
    K.play A s (K.points i) = K.tube 0 :=
  (K.outside _ _ (K.points_outside i)).trans (K.mark.value i)

theorem central (hc : Passage A K.rim) : Coincidence (K.play A (1/2)) K.four (K.tube 0) := by
  refine ⟨K.distinct,fun i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [K.new_foot,play,K.on_foot _ _ K.zero_mem,(hc.zero _ _ K.zero_mem.le).mpr ⟨rfl,rfl⟩]
  · rw [K.first_three]
    exact K.old_values _ _ _

end Data

namespace FilmOn
variable (K : Data u f) (h : FilmOn K.toShape A)

include h

theorem disk_unique {p q : P} (hp : ‖p‖ ≤ K.rim) (hq : ‖q‖ ≤ K.rim)
    (he : K.tube (A t p) = K.tube (A t q)) : p = q :=
  h.distinct t (mem_closedBall_zero_iff.mpr hp) (mem_closedBall_zero_iff.mpr hq)
    (K.embedded (h.image t p hp) (h.image t q hq) he)

theorem center_only {q : Fin 4 → S} (hc : Coincidence (K.play A t) q y) :
    y = K.tube 0 ∧ ∃ p, ‖p‖ < K.rim ∧ A t p = 0 := by
  have hi : ∃ i p, K.uses (q i) p := by
    by_contra! hn
    apply K.good.free y q
    refine ⟨hc.1,fun i => ?_⟩
    exact (K.outside (A t) _ (not_exists.mpr (hn i))).symm.trans (hc.2 i)
  obtain ⟨i,p,hp,he⟩ := hi
  have hz : K.tube (A t p) = y :=
    (K.on_foot _ _ hp).symm.trans ((congrArg (K.play A t) he).trans (hc.2 i))
  have hout (j : Fin 4) (hj : j ≠ i) : ¬∃ r, K.uses (q j) r := by
    rintro ⟨r,hr,hr'⟩
    have hh : K.tube (A t r) = y :=
      (K.on_foot _ _ hr).symm.trans ((congrArg (K.play A t) hr').trans (hc.2 j))
    have hq := h.disk_unique K hr.le hp.le (hh.trans hz.symm)
    exact hj (hc.1 (hr'.symm.trans ((congrArg K.foot hq).trans he)))
  have h₃ : Three f (K.tube (A t p)) := by
    refine ⟨q ∘ i.succAbove,hc.1.comp Fin.succAbove_right_injective,fun j => ?_⟩
    exact (K.outside (A t) _ (hout _ (i.succAbove_ne j))).symm.trans
      ((hc.2 _).trans hz.symm)
  have hh := K.clearance _ (h.image _ _ hp.le) h₃
  exact ⟨hz.symm.trans (congrArg K.tube hh),p,hp,hh⟩

theorem free (t : ℝ) (hn : ∀ p, ‖p‖ ≤ K.rim → A t p ≠ 0) : Free (K.play A t) := by
  intro y q hc
  obtain ⟨p,hp,hz⟩ := (h.center_only K hc).2
  exact hn p hp.le hz

theorem allowed (hn : ∀ t p, ‖p‖ ≤ K.rim → A t p ≠ 0) : Allowed u (K.play A) := by
  have hr := h.regular K
  exact ⟨hr.1,fun t => ⟨hr.2 t,h.free K t (hn t),h.inside K t⟩⟩

theorem time_value (hc : Passage A K.rim) {q : Fin 4 → S}
    (hq : Coincidence (K.play A t) q y) : t = 1/2 ∧ y = K.tube 0 := by
  obtain ⟨hy,p,hp,hz⟩ := h.center_only K hq
  exact ⟨((hc.zero _ _ hp.le).mp hz).1,hy⟩

theorem full (hc : Passage A K.rim) (hx : K.play A (1/2) x = K.tube 0) :
    ∃ i, x = K.four i := by
  by_cases he : ∃ p, K.uses x p
  · obtain ⟨p,hp,rfl⟩ := he
    rw [Data.play,K.on_foot _ _ hp] at hx
    have hz := K.embedded (h.image _ _ hp.le) K.toShape.center hx
    exact ⟨Fin.last 3,(congrArg K.foot ((hc.zero _ _ hp.le).mp hz).2).trans K.new_foot.symm⟩
  rw [Data.play,K.outside _ _ he] at hx
  obtain ⟨i,hi⟩ := K.mark.full _ hx
  exact ⟨i.castSucc,hi.trans (K.first_three i).symm⟩

end FilmOn
end SphereQ.Finger
end
#print axioms SphereQ.Finger.FilmOn.allowed
#print axioms SphereQ.Finger.FilmOn.full
