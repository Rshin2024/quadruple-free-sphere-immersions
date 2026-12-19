import RoomGerm

/-!
# Moving ambient coordinates with prescribed center path and endpoint germs

The two chart orientations must agree. Normalize each germ by its
derivative, connect the derivatives in their common component, and
compose with two normalized deformations in opposite time directions.
All maps are ambient diffeomorphisms, including for times outside [0,1].
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SphereQ.Rooms
open WallSwitch (Ambient)

variable {C₀ C₁ : Ambient} {c : ℝ → Y}

theorem inverse_germ (h : C₀.toWorld =ᶠ[𝓝 0] C₁.toWorld) :
    C₀.toLocal =ᶠ[𝓝 (C₁.toWorld 0)] C₁.toLocal := by
  have ht : Tendsto C₁.toLocal (𝓝 (C₁.toWorld 0)) (𝓝 0) := by
    simpa only [C₁.left 0] using C₁.inverse_smooth.continuous.tendsto (C₁.toWorld 0)
  filter_upwards [ht.eventually h] with y hy
  apply C₀.forward.inj
  rw [C₀.right,hy,C₁.right]

theorem connect (C₀ C₁ : Ambient)
    (h : 0 < Mount.volume (fderiv ℝ C₀.toWorld 0) * Mount.volume (fderiv ℝ C₁.toWorld 0))
    (hc : ContDiff ℝ ∞ c) (h₀ : c 0 = C₀.toWorld 0) (h₁ : c 1 = C₁.toWorld 0) :
    ∃ Q : ℝ → Ambient,
      ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toWorld z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toLocal z.2) ∧
      (∀ t, (Q t).toWorld 0 = c t) ∧
      (Q 0).toWorld =ᶠ[𝓝 0] C₀.toWorld ∧ (Q 1).toWorld =ᶠ[𝓝 0] C₁.toWorld := by
  obtain ⟨A,hA,F,hF,hF₀,hF₁,hFz⟩ := normalized C₀
  obtain ⟨B,hB,G,hG,hG₀,hG₁,hGz⟩ := normalized C₁
  rw [hA,hB] at h
  obtain ⟨M,hM,hMi,hM₀,hM₁⟩ := linear_path A B h
  have hr := hF.retime (s:=fun t => 1-t) (contDiff_const.sub contDiff_id)
  have hj := (translate_family hc).comp
    ((linear_family hM hMi).comp (hr.comp hG))
  obtain ⟨Q,hQ,hs,hi⟩ := hj.realize
  refine ⟨Q,hs,hi,?_,?_,?_⟩
  · intro t
    rw [hQ]
    simp only [comp_apply,hGz,hFz,map_zero,add_zero]
  · filter_upwards [hF₁] with x hx
    rw [hQ]
    simp [hG₀,hM₀,h₀,hx,normalize]
  · filter_upwards [hG₁] with x hx
    rw [hQ]
    simp [hF₀,hM₁,h₁,hx,normalize]

end SphereQ.Rooms
end
#print axioms SphereQ.Rooms.connect
