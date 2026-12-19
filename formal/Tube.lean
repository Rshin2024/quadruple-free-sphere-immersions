import TubePrepare

/-!
# Synthesis of moving tubes on an immersed sphere

A single positive upper width is chosen before any radii or width
functions. Only the old map and the central axes enter the compactness
estimates. The output is one movie on the original unit sphere. Its
endpoint formula is independent of the witnesses.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L : ℝ} {F : Movie} {u : U}

theorem synthesis (D : Data F u L) (hf : Allowed u F) (hu : IsOpen u) :
    ∃ r > (0:ℝ), ∀ l : ℝ → ℝ, ∀ w : ℝ → Width,
      ContDiff ℝ ∞ l → (∀ i, ContDiff ℝ ∞ (fun t => w t i)) →
      (∀ t ∈ Icc (0:ℝ) 1, Small L r (l t) (w t)) →
      let G := D.motion l w
      Allowed u G ∧
      (∀ t ≤ 0, G t = attach (F 0) (D.feet 0) (D.solids 0) (l 0) D.stop D.join D.rim (w 0)) ∧
      (∀ t ≥ 1, G t = attach (F 1) (D.feet 1) (D.solids 1) (l 1) D.stop D.join D.rim (w 1)) ∧
      (∀ t, let s := Real.smoothTransition t
        (∀ i p, ‖p‖ ≤ D.rim i → G t (D.foot i s p) = D.arm s (l s) (w s) i p) ∧
        (∀ x, D.tag s x = none → G t x = F s x) ∧
        (∀ X, D.insideBall s X → ∀ i, MarkedRound.hits (D.label s) (G t) X i ↔
          incidence (l s) (w s) ((D.ambient s).toLocal X) i) ∧
        {X | D.insideBall s X ∧ MarkedRound.ThreeAt (G t) X}.ncard = 8) := by
  obtain ⟨r,hr,h⟩ := threshold D hf.regular hu
  refine ⟨r,hr,fun l w hl hw hW => ?_⟩
  have hs := fun t ht => h (l t) (w t) (hW t ht)
  exact ⟨D.allowed hf hl hw hs,fun _ ht => D.beginning _ _ ht,fun _ ht => D.ending _ _ ht,
    fun t => ⟨fun _ _ hp => (hs _ (clock_mem t)).whole (clock_mem t) hp,
      fun _ hx => D.outside _ _ hx,fun _ hx i => (hs _ (clock_mem t)).inside_label (clock_mem t) hx i,
      (hs _ (clock_mem t)).eight (clock_mem t)⟩⟩

theorem preserve_events (D : Data F u L) (hf : Regular F) (hu : IsOpen u) :
    ∃ r > (0:ℝ), ∀ l : ℝ → ℝ, ∀ w : ℝ → Width,
      ContDiff ℝ ∞ l → (∀ i, ContDiff ℝ ∞ (fun t => w t i)) →
      (∀ t ∈ Icc (0:ℝ) 1, Small L r (l t) (w t)) →
      Regular (D.motion l w) ∧ ∀ t X,
        Routing.FourAt (D.motion l w t) X → Routing.FourAt (F (Real.smoothTransition t)) X := by
  obtain ⟨r,hr,h⟩ := threshold D hf hu
  refine ⟨r,hr,fun l w hl hw hW => ?_⟩
  have hs := fun t ht => h (l t) (w t) (hW t ht)
  exact ⟨D.regular hf hl hw hs,fun t _ => (hs _ (clock_mem t)).four_old (clock_mem t)⟩

end SphereQ.Tubes
end
#print axioms SphereQ.Tubes.synthesis
#print axioms SphereQ.Tubes.preserve_events
#print axioms SphereQ.Tubes.transport
#print axioms SphereQ.Tubes.transport_prepared
