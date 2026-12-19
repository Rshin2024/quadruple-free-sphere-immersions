import ZoomAligned

/-!
# Applying the inverse scaling to a whole sweep

The inner room need only be controlled by the sweep. At the endpoints
the actual tube maps coincide everywhere after undoing the scale and
the foot maps coincide on the common moving source disk.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open WallSwitch (Ambient)
variable {u : U} {f g : Map} {F : Movie} {K N : Kit} {j k d R : Width} {M : ℝ → Kit}
  {s r t : ℝ} {a : Y}

theorem Sweep.zoom (h : Sweep u F M d R) (hf : Regular F) (hs : 0 < s) :
    Sweep u F (fun t => (M t).zoom hs) (divide d s) (divide R s) := by
  constructor
  · exact fun t ht => (h.valid t ht).zoom (hf.2 t) hs
  · intro t ht
    have hh := h.common t ht
    exact ⟨congrArg (fun z => divide z s) hh.1,congrArg (fun z => divide z s) hh.2⟩
  · intro i
    have hc : ContDiff ℝ ∞ (fun z : ℝ × P => (z.1,dilate P s z.2)) :=
      contDiff_fst.prodMk ((dilate P s).contDiff.comp contDiff_snd)
    exact (h.foot i).comp hc.contMDiff
  · intro i
    have hc : ContDiff ℝ ∞ (fun z : ℝ × Section => (z.1,dilate Section s z.2)) :=
      contDiff_fst.prodMk ((dilate Section s).contDiff.comp contDiff_snd)
    exact (h.smooth i).comp hc
  · have hc : ContDiff ℝ ∞ (fun z : ℝ × Y => (z.1,dilate Y s z.2)) :=
      contDiff_fst.prodMk ((dilate Y s).contDiff.comp contDiff_snd)
    exact h.world.comp hc
  · exact (dilate Y s⁻¹).contDiff.comp h.local_map
  · obtain ⟨r,hr,hc⟩ := h.collar
    exact ⟨r/s,div_pos hr hs,fun t ht i => zoom_straight hs i (hc t ht i)⟩

theorem unzoom_tube (hs : 0 < s) (h : N.tube = (K.zoom hs).tube) :
    (N.zoom (inv_pos.mpr hs)).tube = K.tube := by
  funext i z
  change N.tube i (s⁻¹ • z) = _
  rw [h]
  change K.tube i (s • s⁻¹ • z) = _
  rw [smul_inv_smul₀ hs.ne']

theorem unzoom_foot (hs : 0 < s) (h : ∀ i p, ‖p‖ ≤ r → N.foot i p = (K.zoom hs).foot i p)
    (i : J) {p : P} (hp : ‖p‖ ≤ r/s⁻¹) :
    (N.zoom (inv_pos.mpr hs)).foot i p = K.foot i p := by
  change N.foot i (dilate P s⁻¹ p) = _
  rw [h _ _ (dilate_le (inv_pos.mpr hs) hp)]
  change K.foot i (s • s⁻¹ • p) = _
  rw [smul_inv_smul₀ hs.ne']

theorem unzoom_sweep (h : Sweep u F M (fun _ => 1) (fun _ => r))
    (hf : Regular F) (hs : 0 < s) :
    Sweep u F (fun t => (M t).zoom (inv_pos.mpr hs)) (fun _ => s) (fun _ => r/s⁻¹) := by
  have hh : divide (fun _ => 1) s⁻¹ = fun _ => s := by funext i; simp [divide]
  have ha := h.zoom hf (inv_pos.mpr hs)
  rw [hh] at ha
  exact ha

/-- The output systems are now in the original physical units. The
end data have been recut at s but have never been rescaled as maps. -/
theorem common_sweep (hn : NormalizedTransport a) (hK : Valid {a}ᶜ f K)
    (hN : Valid {a}ᶜ g N) (hf : Good {a}ᶜ f) (hg : Good {a}ᶜ g)
    (hal : Aligned f K g N) (hs : 0 < s) (hd : K.stop = fun _ => s)
    (hd' : N.stop = fun _ => s) (h : Trace {a}ᶜ f K.center g N.center) :
    ∃ (G : Movie) (M : ℝ → Kit) (R : ℝ), 0 < R ∧ Allowed {a}ᶜ G ∧
      Sweep {a}ᶜ G M (fun _ => s) (fun _ => R) ∧ G 0 = f ∧ G 1 = g ∧
      (M 0).tube = K.tube ∧ (M 1).tube = N.tube ∧
      (∀ i p, ‖p‖ ≤ R → (M 0).foot i p = K.foot i p) ∧
      (∀ i p, ‖p‖ ≤ R → (M 1).foot i p = N.foot i p) := by
  have h₁ := hK.zoom hf.imm hs
  have h₂ := hN.zoom hg.imm hs
  have h₃ := hal.zoom hK hN hf.imm hg.imm hs
  have hz : Trace {a}ᶜ f (K.zoom hs).center g (N.zoom hs).center := by
    rwa [Kit.zoom_center,Kit.zoom_center]
  have hstop (A : Kit) (ha : A.stop = fun _ => s) (i : J) : (A.zoom hs).stop i = 1 := by
    change A.stop i / s = 1
    rw [ha,div_self hs.ne']
  obtain ⟨F,Q,hQ⟩ := hz.rooms h₁ h₂ h₃.ambient
  obtain ⟨G,M,r,hr,hG,hM,h0,h1,ht0,ht1,hf0,hf1⟩ :=
    hn f g _ _ F Q h₁ h₂ h₃ (hstop K hd) (hstop N hd') hQ
  exact ⟨G,_,r/s⁻¹,div_pos hr (inv_pos.mpr hs),hG,unzoom_sweep hM hG.regular hs,h0,h1,
    unzoom_tube hs ht0,unzoom_tube hs ht1,
    fun i _ hp => unzoom_foot hs hf0 i hp,fun i _ hp => unzoom_foot hs hf1 i hp⟩

end SphereQ.Attachments
end
