import FullGPWindows

/-!
# No additional events after a small perturbation

Compactness in time and in all four source entries makes the local
windows exhaustive. Index their surviving solutions by the old event
times and count their distinct spacetime values. A safe shear then
preserves this count as a count of distinct times.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP
open Trace (Coefficients variation)

variable {F : Movie}

theorem no_root (hf : Regular F) {t : ℝ} {q : Fin 4 → S}
    (hn : ¬ ∃ z, Coincidence (F t) q z) :
    ∀ᶠ w : Coefficients × Tuple in 𝓝 (0,(t,q)),
      ¬∃ z, Coincidence (variation F w.1 w.2.1) w.2.2 z := by
  have hs : Imm (Trace.surfaces hf.1 (0,t)).map := by
    change Imm (variation F 0 t)
    rw [Trace.variation_zero]
    exact hf.2 t
  have hq : ¬∃ z, Meets (Trace.surfaces hf.1 (0,t)).map q z := by
    change ¬∃ z, Meets (variation F 0 t) q z
    rw [Trace.variation_zero]
    exact hn
  have ht : Tendsto (fun w : Coefficients × Tuple => ((w.1,w.2.1),w.2.2))
      (𝓝 (0,(t,q))) (𝓝 ((0,t),q)) :=
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).tendsto _
  exact ht.eventually (avoid_near (Trace.first hf.1) hs (by decide) hq)

theorem exhaustive (hf : Regular F)
    {p : times F 0 1 → Fin 4 → S} {y : times F 0 1 → Y}
    {A : times F 0 1 → World →L[ℝ] Levels}
    (ho : ∀ a : times F 0 1, Ordinary F a.val (y a) (p a) (A a))
    {U : times F 0 1 → Set (Data 4)}
    (hu : ∀ a : times F 0 1, U a ∈ 𝓝 (a.val,0,y a)) :
    ∀ᶠ d : Coefficients in 𝓝 0, ∀ w ∈ events (variation F d),
      ∃ a r, InWindow F (p a) (U a) d r ∧ (r.1,r.2.2) = w := by
  suffices ∀ᶠ d : Coefficients in 𝓝 0, ∀ z ∈ (I ×ˢ (univ : Set (Fin 4 → S))),
      ∀ v, Coincidence (variation F d z.1) z.2 v →
        ∃ a r, InWindow F (p a) (U a) d r ∧ r.1 = z.1 ∧ r.2.2 = v by
    filter_upwards [this] with d hd
    rintro ⟨t,v⟩ ⟨ht,q,hq⟩
    obtain ⟨a,r,hr,ht',hv⟩ := hd (t,q) ⟨ht,mem_univ _⟩ v hq
    exact ⟨a,r,hr,Prod.ext ht' hv⟩
  apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
  rintro ⟨t,q⟩ ⟨ht,_⟩
  by_cases he : ∃ v, Coincidence (F t) q v
  · obtain ⟨v,hv⟩ := he
    let a : times F 0 1 := ⟨t,ht,fun h => h v q hv⟩
    filter_upwards [reform hf (ho a) hv (hu a)] with w hw z hz
    exact ⟨a,hw z hz⟩
  filter_upwards [no_root hf he] with w hw z hz
  exact (hw ⟨z,hz⟩).elim

theorem event_count (hf : Regular F) (ht : TransverseOn F 0 1)
    (h0 : Free (F 0)) (h1 : Free (F 1)) :
    ∀ᶠ d : Coefficients in 𝓝 0,
      (events (variation F d)).ncard = (times F 0 1).ncard := by
  have hfin := ht.finite hf
  have : Finite (times F 0 1) := hfin.to_subtype
  obtain ⟨W,hw,hdis⟩ := hfin.t2_separation
  choose y p A ho using fun a : times F 0 1 => ht a.val a.property
  choose U hu hm hs using fun a : times F 0 1 => window hf (ho a)
    (restrict_time h0 h1 a.property) ((hw a.val).2.mem_nhds (hw a.val).1)
  filter_upwards [eventually_all.mpr hs,exhaustive hf ho (U:=U)
    (fun a => (hu a).mem_nhds (hm a))] with d hd hall
  choose r hr huniq using fun a => (hd a).2
  let g := fun a : times F 0 1 => ((r a).1,(r a).2.2)
  have h₁ (a : times F 0 1) : g a ∈ events (variation F d) := by
    obtain ⟨_,ht',hi⟩ := (hd a).1 _ (hr a).1
    exact ⟨Ioo_subset_Icc_self ht',_,meets_of_system hi (hr a).2⟩
  have hW (a : times F 0 1) : (g a).1 ∈ W a.val := ((hd a).1 _ (hr a).1).1
  symm
  apply Set.ncard_congr (fun t ht => g ⟨t,ht⟩) (fun t ht => h₁ ⟨t,ht⟩)
  · intro s t hs ht hst
    by_contra hne
    have hm' := hW ⟨s,hs⟩
    rw [hst] at hm'
    exact disjoint_left.mp (hdis hs ht hne) hm' (hW ⟨t,ht⟩)
  · intro w hw'
    obtain ⟨a,z,hz,hz'⟩ := hall w hw'
    rw [huniq a z hz] at hz'
    exact ⟨a.val,a.property,hz'⟩

theorem shear_count {b : Tilt} (hf : Regular F) (hb : Prepared F b) :
    (times (tilted F b) 0 1).ncard = (events F).ncard := by
  symm
  apply Set.ncard_congr (fun w _ => clock b w)
  · rintro ⟨t,y⟩ ⟨ht,p,hp⟩
    have hc (i) : track F b (p i) t = clock b (t,y) := by rw [track,hp.2]
    have h₀ : track F b (p 0) 0 = 0 := clock_off _ _ (by simp)
    have h₁ : track F b (p 0) 1 = 1 := clock_off _ _ (by simp)
    have hm := (hb.safe.track_mono (p 0)).monotone
    refine ⟨⟨h₀.symm.trans_le ((hm ht.1).trans_eq (hc 0)),
      (hc 0).symm.trans_le ((hm ht.2).trans_eq h₁)⟩,fun h => h y p ⟨hp.1,fun i => ?_⟩⟩
    rw [← hc i,tilted,hb.safe.left,hp.2]
  · exact fun _ _ hs ht => hb.separated hs ht
  · rintro s ⟨hs,hn⟩
    change ¬ Free _ at hn
    unfold Free at hn
    push Not at hn
    obtain ⟨y,q,hq⟩ := hn
    obtain ⟨t,ht,hc,hr,_⟩ := hb.safe.original_fibre hf.1 hs hq
    exact ⟨(t,y),⟨ht,q,hr⟩,hc⟩

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.event_count
#print axioms SphereQ.FullGP.shear_count
