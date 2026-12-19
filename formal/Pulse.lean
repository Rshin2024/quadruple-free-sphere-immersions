import PulseCut

/-!
# Smooth decomposition of quaternion loops on the two-sphere

A simultaneous perturbation of the three imaginary coordinates gives
a finite list of transverse negative-axis hits with distinct times. A
one-hit loop is related to one of the two orientations of a specified
atom. In the multiple-hit case an identity pause gives two strictly
shorter lists. This induction uses only the smooth homotopies in the
statement of PulseRules.
-/

noncomputable section
namespace SphereQ.Loops
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace Pulse

theorem generic_induction {U : QuaternionPath → Prop} (rules : PulseRules U)
    (q : QuaternionPath) (h : Generic q) : U q := by
  generalize hn : (hits q).ncard = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    rcases Set.eq_empty_or_nonempty (hits q) with he|⟨z,hz⟩
    · exact avoid rules h.loop he
    by_cases hu : ∀ y ∈ hits q, y = z
    · exact one_hit rules h (Set.Subset.antisymm
        (show hits q ⊆ {z} from fun y hy => hu y hy) (singleton_subset_iff.mpr hz))
    push Not at hu
    obtain ⟨y,hy,hne⟩ := hu
    obtain ⟨s,hs,hfree,⟨u,hu,h1⟩,⟨v,hv,h2⟩⟩ := split_time h hy hz hne
    obtain ⟨r,hr,he,hslice,hchange⟩ := pause rules h hs hfree
    have hl := cut_generic hr hs.1 le_rfl hs.2.le hr.loop.start hslice
    have hh := cut_generic hr hs.2 hs.1.le le_rfl hslice hr.loop.finish
    rw [← he] at hu hv hn
    have hlt := cut_strict hr hs.1 le_rfl hs.2.le hv (fun hw => h2.not_ge hw.2)
    have hgt := cut_strict hr hs.2 hs.1.le le_rfl hu (fun hw => h1.not_ge hw.1)
    apply hchange.mpr
    exact rules.split hr.loop s hs hslice
      (ih _ (hlt.trans_eq hn) _ hl rfl) (ih _ (hgt.trans_eq hn) _ hh rfl)

end Pulse

theorem pulse_induction : PulseInduction := by
  intro P hP q hq
  obtain ⟨r,hr,he⟩ := Pulse.perturb hP hq
  exact he.mpr (Pulse.generic_induction hP r hr)

end SphereQ.Loops
end
#print axioms SphereQ.Loops.Pulse.perturb
#print axioms SphereQ.Loops.Pulse.Generic.finite
#print axioms SphereQ.Loops.Pulse.atom_rank
#print axioms SphereQ.Loops.Pulse.one_hit
#print axioms SphereQ.Loops.pulse_induction
