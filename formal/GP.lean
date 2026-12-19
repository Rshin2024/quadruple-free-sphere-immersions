import GPOrdinary
import SphereStatement
import SmaleConnectivity

/-!
# Relative general position for regular sphere movies

A polynomial perturbation gives independent trace normals and excludes
fivefold points. A change of time separates the remaining events and
makes each spatial triple independent. Both perturbations preserve the
closed tails, and the whole construction can be made uniformly small.
-/

noncomputable section
open Set Filter Function
open scoped Topology
namespace SphereQ
namespace GP
variable {F : Movie} {ε : ℝ}

theorem small_polynomial (hs : Smooth F) (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 (0 : Coeff), ∀ t x, dist (vary F B t x) (F t x) < ε := by
  have hn : ∀ᶠ B in 𝓝 (0 : Coeff), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      dist (vary F B t x) (F t x) < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply uniform_eventual
    intro x
    have hc : Continuous (fun z : (Coeff × ℝ) × S =>
        dist (vary F z.1.1 z.1.2 z.2) (F z.1.2 z.2)) :=
      (vary_continuous hs).dist (hs.cont.comp (continuous_fst.snd.prodMk continuous_snd))
    exact (hc.tendsto ((0,t),x)).eventually
      (gt_mem_nhds (by change dist (vary F 0 t x) (F t x) < ε; rwa [vary_zero,dist_self]))
  filter_upwards [hn] with B hb
  intro t x
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · exact hb t (Ioo_subset_Icc_self ht) x
  · rwa [vary_off _ _ ht,dist_self]

theorem small_tilt (hs : Smooth F) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (0 : Tilt), ∀ s x, dist (tilted F b s x) (F s x) < ε := by
  have hn : ∀ᶠ b in 𝓝 (0 : Tilt), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      dist (F t x) (F (track F b x t) x) < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply uniform_eventual
    intro x
    let T := fun z : (Tilt × ℝ) × S => track F z.1.1 z.2 z.1.2
    have hc : Continuous (fun z : (Tilt × ℝ) × S => F z.1.2 z.2) :=
      hs.cont.comp (continuous_fst.snd.prodMk continuous_snd)
    have ht : Continuous T := continuous_fst.snd.add
      (continuous_fst.fst.clm_apply
        (weighted_smooth.continuous.comp (continuous_fst.snd.prodMk hc)))
    have hd := hc.dist (hs.cont.comp (ht.prodMk continuous_snd))
    have he : track F 0 x t = t := by simp [track,clock]
    exact (hd.tendsto ((0,t),x)).eventually
      (gt_mem_nhds (by change dist (F t x) (F (track F 0 x t) x) < ε; rwa [he,dist_self]))
  filter_upwards [hn,safe_near hs] with b hb hsafe
  intro s x
  by_cases hm : s ∈ Ioo (0 : ℝ) 1
  · have hh := hb _ (hsafe.old_mem hs x (Ioo_subset_Icc_self hm)) x
    rw [hsafe.right hs] at hh
    exact hh
  · rwa [hsafe.tilted_off hm,dist_self]

end GP

variable {F : Movie} {u : U}

/-- A uniformly small perturbation relative to both whole tails. -/
theorem relative_general_position (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) (h0 : Free (F 0)) (h1 : Free (F 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Movie, Regular G ∧ (∀ t x, G t x ∈ u) ∧ TransverseOn G 0 1 ∧
      (∀ t ∉ Ioo (0 : ℝ) 1, G t = F t) ∧ ∀ t x, dist (G t x) (F t x) < ε := by
  obtain ⟨B,hB,hr,hin,h4,h5⟩ := GP.polynomial_step h hu hf _
    (GP.small_polynomial h.1 (half_pos hε))
  let H := GP.vary F B
  have he : ∀ t ∉ Ioo (0 : ℝ) 1, H t = F t := fun _ => GP.vary_off F B
  have hs : GP.Stage H :=
    ⟨hr,by rw [he 0 (by simp)]; exact h0,by rw [he 1 (by simp)]; exact h1,h4,h5⟩
  obtain ⟨b,hb,hp⟩ := hs.prepare (GP.small_tilt hr.1 (half_pos hε))
  refine ⟨GP.tilted H b,hp.safe.regular hr,fun t x => hin (GP.oldTime H b x t) x,
    hp.transverse hs,fun t ht => (hp.safe.tilted_off ht).trans (he t ht),?_⟩
  intro t x
  have hd := add_lt_add (hb t x) (hB t x)
  rw [add_halves] at hd
  exact (dist_triangle _ (H t x) _).trans_lt hd

theorem general_position_fixed (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) (h0 : Free (F 0)) (h1 : Free (F 1)) :
    ∃ G : Movie, Regular G ∧ (∀ t x, G t x ∈ u) ∧ TransverseOn G 0 1 ∧
      G 0 = F 0 ∧ G 1 = F 1 := by
  obtain ⟨G,hr,hi,ht,he,_⟩ := relative_general_position h hu hf h0 h1 zero_lt_one
  exact ⟨G,hr,hi,ht,he 0 (by simp),he 1 (by simp)⟩

theorem general_position (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) (h0 : Free (F 0)) (h1 : Free (F 1)) :
    ∃ G : Movie, Regular G ∧ (∀ t x, G t x ∈ u) ∧ TransverseOn G 0 1 ∧
      Joined u (F 0) (G 0) ∧ Joined u (F 1) (G 1) := by
  obtain ⟨G,hr,hi,ht,he,he'⟩ := general_position_fixed h hu hf h0 h1
  refine ⟨G,hr,hi,ht,?_,?_⟩
  · rw [he]
    exact Joined.refl ⟨h.2 _,h0,hf _⟩
  · rw [he']
    exact Joined.refl ⟨h.2 _,h1,hf _⟩

theorem regular_event_chain (h : Regular F) (hu : IsOpen u) (hf : ∀ t x, F t x ∈ u)
    {x z : Classes u} (hx : At u (F 0) x) (hz : At u (F 1) z) :
    ∃ n : ℕ, Chain (Both u) n x z := by
  obtain ⟨G,hr,hi,ht,h0,h1⟩ := general_position_fixed h hu hf hx.good.free hz.good.free
  rw [← h0] at hx
  rw [← h1] at hz
  exact ⟨_,event_chain hr hu hi zero_le_one ht hx hz⟩

/-- All unpunctured classes are connected by a finite chain of actual
ordinary crossings, each admitting the two local insertion comparisons. -/
theorem insertion_chain_connected (x z : Classes univ) :
    ∃ n : ℕ, Chain (Both univ) n x z := by
  obtain ⟨f,hf⟩ := exists_representative x
  obtain ⟨g,hg⟩ := exists_representative z
  obtain ⟨H,hr,h0,h1⟩ := smale f.property.imm g.property.imm
  exact regular_event_chain hr isOpen_univ (fun _ _ => mem_univ _)
    (by rw [h0]; exact ⟨f.property,hf⟩) (by rw [h1]; exact ⟨g.property,hg⟩)

end SphereQ
end
#print axioms SphereQ.relative_general_position
#print axioms SphereQ.general_position_fixed
#print axioms SphereQ.general_position
#print axioms SphereQ.insertion_chain_connected
