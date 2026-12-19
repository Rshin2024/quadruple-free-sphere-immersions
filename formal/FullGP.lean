import FullGPLocus

/-!
# Sharp event counts with all lower coincidence equations regular

At generic endpoints the set of achievable event counts is unchanged
by imposing general position on the ordered pair and triple loci. The
same relative perturbation gives regular interior equations even for
nongeneric endpoints.
-/
noncomputable section
open Set Function
namespace SphereQ
namespace FullGP

variable {f g : Map}

/-- Perturb a given movie relative to the ends with all ordered
multiple loci in general position. The arbitrary open target permits,
in particular, a fixed forbidden point. -/
theorem general_position {F : Movie} {u : U} {ε : ℝ}
    (hf : Regular F) (hu : IsOpen u) (hi : ∀ t x, F t x ∈ u)
    (h0 : Free (F 0)) (h1 : Free (F 1))
    (ha : Access.Generic (F 0)) (hb : Access.Generic (F 1)) (hε : 0 < ε) :
    ∃ G, Generic G ∧ Relative F G u ε := by
  obtain ⟨G,hG⟩ := relative hf hu hi h0 h1 hε
  exact ⟨G,hG.generic h0 h1 ha hb,hG⟩

theorem counts_eq (h0 : Free f) (h1 : Free g)
    (ha : Access.Generic f) (hb : Access.Generic g) :
    counts f g = SphereQ.counts f g := by
  ext n
  constructor
  · rintro ⟨F,hF,hf,hg,hn⟩
    exact ⟨F,hF.regular,hF.ordinary,hf,hg,hn⟩
  rintro ⟨F,hF,ht,rfl,rfl,hn⟩
  obtain ⟨G,hG⟩ := relative hF isOpen_univ (fun _ _ => mem_univ _) h0 h1 zero_lt_one
  exact ⟨G,hG.generic h0 h1 ha hb,hG.start,hG.finish,(hG.stable ht).trans hn⟩

theorem sharp_count (hf : Good univ f) (hg : Good univ g)
    (ha : Access.Generic f) (hb : Access.Generic g) (hn : ¬Joined univ f g) :
    IsLeast (counts f g) 1 := by
  rw [counts_eq hf.free hg.free ha hb]
  exact SphereQ.sharp_count hf hg hn

theorem one_event (hf : Good univ f) (hg : Good univ g)
    (ha : Access.Generic f) (hb : Access.Generic g) (hn : ¬Joined univ f g) :
    ∃ F : Movie, Generic F ∧ F 0 = f ∧ F 1 = g ∧ (times F 0 1).ncard = 1 :=
  (sharp_count hf hg ha hb hn).1

theorem zero_iff (h0 : Free f) (h1 : Free g)
    (ha : Access.Generic f) (hb : Access.Generic g) :
    0 ∈ counts f g ↔ Joined univ f g := by
  rw [counts_eq h0 h1 ha hb]
  exact SphereQ.zero_iff

theorem parity {F : Movie} (h : Generic F) :
    Joined univ (F 0) (F 1) ↔ (times F 0 1).ncard % 2 = 0 :=
  SphereQ.parity h.regular zero_le_one h.ordinary h.start h.finish

end FullGP

theorem one_ordinary_with_lower_loci {f g : Map}
    (hf : Good univ f) (hg : Good univ g) (hn : ¬ Joined univ f g) :
    ∃ G : Movie, Regular G ∧ G 0 = f ∧ G 1 = g ∧ TransverseOn G 0 1 ∧
      (times G 0 1).ncard = 1 ∧ FullGP.NoFive G ∧
      ∀ n, 2 ≤ n → n ≤ 4 →
        IsCompact (FullGP.ordered G n) ∧ FullGP.Interior G n := by
  obtain ⟨F,hF,ht,rfl,rfl,hc⟩ := (sharp_count hf hg hn).1
  obtain ⟨G,hG⟩ := FullGP.relative hF isOpen_univ (fun _ _ => mem_univ _)
    hf.free hg.free zero_lt_one
  exact ⟨G,hG.regular,hG.start,hG.finish,hG.ordinary,(hG.stable ht).trans hc,
    hG.no_five,fun n hl hu =>
      ⟨FullGP.compact_ordered hG.regular (by omega),hG.lower n hl hu⟩⟩

end SphereQ
end
#print axioms SphereQ.FullGP.general_position
#print axioms SphereQ.FullGP.counts_eq
#print axioms SphereQ.FullGP.sharp_count
#print axioms SphereQ.FullGP.one_event
#print axioms SphereQ.FullGP.zero_iff
#print axioms SphereQ.FullGP.parity
#print axioms SphereQ.one_ordinary_with_lower_loci
