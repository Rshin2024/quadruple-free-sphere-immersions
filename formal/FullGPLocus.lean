import FullGPPlane

/-!
# Local normal forms of all ordered multiple point loci

The ambient change of variables is made in the ordinary product of
stereographic charts. At an interior point the locus is an open
part of a coordinate plane. At a time endpoint it is the restriction
of that plane to a nontrivial closed half-space.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {F : Movie} {k n : ℕ} {c : Fin (k+1) → S} {t : ℝ} {y : Y}

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin (4-n))

theorem vars_dim (hk : k+1 ≤ 4) :
    finrank ℝ (Variables (k+1)) = finrank ℝ (Plane (k+1)) + finrank ℝ (Equations k) := by
  rw [equations_dim]
  simp [Variables,Plane,finrank_prod,finrank_pi_fintype,P]
  omega

theorem boundary_rank (hf : Regular F) (h : Locus F (k+1))
    (ht : t ∈ I) (hp : Meets (F t) c y) :
    let A := fderiv ℝ (reduced F c) (t,0)
    Surjective A ∧
      (boundary t (k+1) = 0 ∨ Surjective ((boundary t (k+1)).prod A)) := by
  intro A
  by_cases hm : t ∈ OpenI
  · exact ⟨reduced_center hf.1 h.interior hp hm,.inl ((boundary_zero ht _).mpr hm)⟩
  have he : t = 0 ∨ t = 1 := by
    by_cases ht₀ : t = 0
    · exact .inl ht₀
    exact .inr (Classical.byContradiction fun h' =>
      hm ⟨ht.1.lt_of_ne (Ne.symm ht₀),ht.2.lt_of_ne h'⟩)
  have hs : Endpoint (F t) (k+1) := by
    rcases he with h'|h'
    · rw [h'];exact h.start
    · rw [h'];exact h.finish
  have hr : Surjective ((time (k+1)).prod A) := reduced_end hf hs hp
  refine ⟨?_,.inr ?_⟩
  · intro b
    obtain ⟨v,hv⟩ := hr (0,b)
    exact ⟨v,congrArg Prod.snd hv⟩
  · rcases he with h'|h'
    · rw [show boundary t (k+1) = time (k+1) from if_pos h']
      exact hr
    · rw [show boundary t (k+1) = -time (k+1) by simp [h',boundary]]
      rintro ⟨s,b⟩
      obtain ⟨v,hv⟩ := hr (-s,b)
      have hs' : time (k+1) v = -s := congrArg Prod.fst hv
      exact ⟨v,Prod.ext ((congrArg Neg.neg hs').trans (neg_neg s)) (congrArg (fun z => z.2) hv)⟩

theorem local_equations (ht : t ∈ I) (hi : Injective c) :
    ∀ᶠ z in 𝓝 ((t,0):Variables (k+1)), patch c z ∈ ordered F (k+1) ↔
      reduced F c z = 0 ∧ 0 ≤ boundary t (k+1) (z-(t,0)) := by
  let x := ((t,0) : Variables (k+1))
  have hc (i) : Continuous (fun z : Variables (k+1) => param (c i) (z.2 i)) :=
    (param_smooth (c i)).continuous.comp ((continuous_apply i).comp continuous_snd)
  have hm : ∀ᶠ z in 𝓝 x, ∀ i j, i ≠ j →
      param (c i) (z.2 i) ≠ param (c j) (z.2 j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hn : param (c i) (x.2 i) ≠ param (c j) (x.2 j) := by simpa [x] using hi.ne he
    exact ((((hc i).continuousAt (x:=x)).ne_iff_eventually_ne
      (hc j).continuousAt).mp hn).mono fun _ hh _ => hh
  filter_upwards [time_test ht (k+1),hm] with z hz hz'
  have hin : Injective (fun i => param (c i) (z.2 i)) :=
    fun i j h => Classical.byContradiction fun hn => hz' _ _ hn h
  rw [reduced_iff,hz,and_iff_right hin,and_comm]

theorem Locus.normal_form (h : Locus F (k+1)) (hf : Regular F) (hk : k+1 ≤ 4)
    (hm : (t,c) ∈ ordered F (k+1)) :
    FlatAt (Plane (k+1)) (Equations k) (patch c ⁻¹' ordered F (k+1)) (t,0) (t ∈ OpenI) := by
  obtain ⟨ht,y,hp⟩ := hm
  change t ∈ I at ht
  obtain ⟨ha,hr⟩ := boundary_rank hf h ht hp
  have hz : reduced F c (t,0) = 0 := by
    have he : patch c (t,0) ∈ ordered F (k+1) := by rw [patch_at];exact ⟨ht,y,hp⟩
    exact ((reduced_iff c _).mp he).2.2
  have hs : ContDiff ℝ ∞ (reduced F c) :=
    (remove k).contDiff.comp (rows_smooth hf.1 c)
  exact flatten (Plane (k+1)) hs hz ha _ hr (vars_dim hk)
    (local_equations ht hp.1) (boundary_zero ht _)

theorem Generic.normal_form (h : Generic F) (hl : 2 ≤ k+1) (hu : k+1 ≤ 4)
    (hm : (t,c) ∈ ordered F (k+1)) :
    FlatAt (Plane (k+1)) (Equations k) (patch c ⁻¹' ordered F (k+1)) (t,0) (t ∈ OpenI) :=
  (h.orderedLocus _ hl hu).normal_form h.regular hu hm

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.Generic.normal_form
