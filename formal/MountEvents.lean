import MountOrdinary

/-!
# Completeness and isolation of the mounted event list
-/

noncomputable section
namespace Mount.Window
open Set Filter Topology Function
open TestSpheres (Pt Param z residual Ready fourDistinct Scale eventTime crossingPt)
open SphereQ (S U Map Movie Ordinary)
open ChartMovie.Crossing (World Levels)
open scoped ContDiff

variable {f : Map} {x : S} {u : U} (W : Window f x u) {r : ℝ}

theorem four_ordinary (hf : SphereQ.Good u f) (h : Scale r) (b : Signs)
    (e : Equiv.Perm (Fin 4)) :
    let a := TestSpheres.firstFour ∘ e
    ∃ p, (∀ j, W.label (p j) = some (a j)) ∧
      Ordinary (W.four r b) 0 (W.world 0) p
        (fderiv ℝ (W.equations (TestSpheres.fourPath r) 0 0 a b) 0) := by
  refine W.ordinary hf.imm (TestSpheres.four_smooth r) h.four_ready origin_study
    (index_four.inj.comp e.injective)
    (h.four_transverse e (fun _ => (TestSpheres.orientation_sign _).ne)) ?_
    (fun Y he => ((W.four_singular hf.free h b 0 Y).mp he).2)
  intro i
  rw [TestSpheres.four_middle h.pos (t := 0) (by linarith [h.pos]) (by linarith [h.pos])]
  rw [and_iff_left (show TestSpheres.residual (0,0) 0 (z i) = 0 by simp [TestSpheres.residual,TestSpheres.sq])]
  rw [index_four.all]
  exact ⟨fun ⟨j,hj⟩ => ⟨e.symm j,by simp [hj]⟩,fun ⟨j,hj⟩ => ⟨e j,hj⟩⟩

theorem five_ordinary (hf : SphereQ.Good u f) (h : Scale r) (b : Signs)
    (s : Bool) (i : Fin 5) (e : Equiv.Perm (Fin 4)) :
    let a := i.succAbove ∘ e
    ∃ p, (∀ j, W.label (p j) = some (a j)) ∧
      Ordinary (W.five r b) (eventTime r s i) (W.world (crossingPt r s i)) p
        (fderiv ℝ (W.equations (TestSpheres.loop r) (eventTime r s i)
          (crossingPt r s i) a b) 0) := by
  refine W.ordinary hf.imm (TestSpheres.loop_smooth r) h.loop_ready (crossing_study h s i)
    (Fin.succAbove_right_injective.comp e.injective)
    (h.five_transverse s i e (fun _ => (TestSpheres.orientation_sign _).ne)) ?_
    (fun Y => (W.five_distinct hf.free h b s i Y).mp)
  intro j
  rw [TestSpheres.loop_crossing h.pos h.small]
  constructor
  · rintro ⟨_,he⟩
    have hji : j ≠ i := by
      rintro rfl
      exact TestSpheres.fifth_ne h.pos s j he
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
    exact ⟨e.symm k,by simp [hk]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨Nat.zero_le _,(i.succAbove (e k)).isLt⟩,
      (TestSpheres.crossing_quadruple r s i _).mpr rfl (e k)⟩

theorem singular_iff (F : Movie) (t : ℝ) :
    t ∈ SphereQ.singular F ↔ ∃ Y, fourDistinct (F t) Y := by
  change (¬SphereQ.Free (F t)) ↔ _
  unfold SphereQ.Free SphereQ.Coincidence
  push Not
  rfl

theorem four_times (hf : SphereQ.Free f) (h : Scale r) (b : Signs) :
    SphereQ.singular (W.four r b) = {0} := by
  ext t
  rw [singular_iff,Set.mem_singleton_iff]
  exact ⟨fun ⟨Y,he⟩ => ((W.four_singular hf h b t Y).mp he).1,
    fun ht => ⟨_,(W.four_singular hf h b t _).mpr ⟨ht,rfl⟩⟩⟩

theorem loop_times (hf : SphereQ.Free f) (h : Scale r) (b : Signs) :
    SphereQ.singular (W.five r b) =
      Set.range (fun a : Bool × Fin 5 => eventTime r a.1 a.2) :=
  (Set.ext (fun _ => singular_iff _ _)).trans (W.five_times hf h b)

theorem four_transverse (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) (a d : ℝ) :
    SphereQ.TransverseOn (W.four r b) a d := by
  rintro t ⟨_,ht⟩
  rw [W.four_times hf.free h] at ht
  obtain rfl : t = 0 := ht
  obtain ⟨p,_,hp⟩ := W.four_ordinary hf h b (Equiv.refl _)
  exact ⟨_,p,_,hp⟩

theorem five_transverse (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) (a d : ℝ) :
    SphereQ.TransverseOn (W.five r b) a d := by
  rintro t ⟨_,ht⟩
  rw [W.loop_times hf.free h] at ht
  obtain ⟨⟨s,i⟩,rfl⟩ := ht
  obtain ⟨p,_,hp⟩ := W.five_ordinary hf h b s i (Equiv.refl _)
  exact ⟨_,p,_,hp⟩

theorem five_interval_count (hf : SphereQ.Free f) (h : Scale r) (b : Signs) :
    (SphereQ.times (W.five r b) 0 (805*r)).ncard = 10 := by
  rw [SphereQ.times,W.loop_times hf h]
  have hs : Set.range (fun a : Bool × Fin 5 => eventTime r a.1 a.2) ⊆ Icc 0 (805*r) := by
    rintro _ ⟨⟨s,i⟩,rfl⟩
    have hp := h.pos
    cases s
    · exact ⟨by linarith [(TestSpheres.bottom_time hp h.small i).1],
        by linarith [(TestSpheres.bottom_time hp h.small i).2]⟩
    · exact ⟨by linarith [(TestSpheres.top_time hp h.small i).1],
        by linarith [(TestSpheres.top_time hp h.small i).2]⟩
  rw [Set.inter_eq_self_of_subset_right hs,← TestSpheres.event_set h.pos h.small]
  exact TestSpheres.exactly_ten h.pos h.small

end Mount.Window
