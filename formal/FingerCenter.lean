import FingerTrace

/-! # The marked triple is the center of the retained coordinates -/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Trace)
open SphereQ.Convert (site)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s R : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}

theorem centered (M : EventModel F t (K.tube 0) K.four A ε)
    (hf : ∀ s z, z ∉ K.support → F s z = f z) :
    ∀ᶠ s in 𝓝 (0:ℝ), M.ψ (s,0) = 0 := by
  have hh : Tendsto (fun s : ℝ => (s,(0:Y))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [hh.eventually M.local_fibres,hh.eventually M.equations] with s hg he
  have hx (i : Fin 3) : axis i (M.χ (s,0)) = 0 := by
    apply (he.1 i).1.mpr
    have hc := M.centre i.castSucc
    rw [at_center,M.order.first,K.first_three] at hc
    have h₁ := hg.2 i.castSucc
    simp only [M.order.first] at h₁
    apply h₁.iff.mpr
    refine ⟨K.points (M.p i),hc,?_⟩
    change F (t+s) (K.points (M.p i)) - K.tube 0 = 0
    rw [hf _ _ (K.retained _),K.mark.value,sub_self]
  have hχ : M.χ (s,0) = 0 := Prod.ext (hx 0) (Prod.ext (hx 1) (hx 2))
  simpa only [hχ] using M.ambient.left s 0

theorem site_limit (M : EventModel F t (K.tube 0) K.four A ε)
    (hs : M.ψ (s,0) = 0) :
    Tendsto (fun L => site M L s) (𝓝[>] (0:ℝ)) (𝓝 (K.tube 0)) := by
  have hc : Continuous (fun L => site M L s) :=
    continuous_const.add (M.ambient.inv_smooth.continuous.comp
      (f:=fun L => (s,pole L)) (continuous_const.prodMk
        (continuous_id.prodMk (continuous_id.prodMk continuous_id))))
  have h0 : site M 0 s = K.tube 0 := by
    rw [site,show pole 0 = 0 from rfl,hs,add_zero]
  simpa only [h0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

theorem follow_site {L : ℝ}
    (h : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (M : EventModel F t (K.tube 0) K.four A ε) (hL : 0 < L)
    (hs : t+s ≤ 1) (hle : window L ≤ s)
    (hi : ∀ j ∈ Icc (window L) s, site M L j ∉ range (F (t+j))) :
    Trace u (F (t+window L)) (site M L (window L)) (F (t+s)) (site M L s) := by
  have hp : 0 < window L := by unfold window;positivity
  have hc : ContDiff ℝ ∞ (fun v : ℝ => t+v) := contDiff_const.add contDiff_id
  exact interval_trace (F:=fun v => F (t+v)) (h.regular.retime hc)
    (fun _ => h.inside _) hle (fun j hj => h.free
      ⟨by linarith [h.time.1,hj.1],by linarith [hj.2]⟩ (by linarith [hj.1]))
    (Convert.site_smooth M L) hi

theorem suffix (h : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (hf : ∀ s z, z ∉ K.support → F s z = f z)
    (he : FixedJoin u K.supportᶜ (F 1) f) (hs : 0 < s) (hb : t+s < 1) :
    FixedJoin u K.supportᶜ (F (t+s)) f := by
  apply FixedJoin.trans _ he
  apply FixedJoin.interval h.regular h.inside hb.le
  · intro v hv
    exact h.free ⟨by linarith [hv.1,h.time.1],hv.2⟩ (by linarith [hv.1])
  intro v z hz
  rw [hf _ _ hz,hf _ _ hz]

end SphereQ.Finger
end
#print axioms SphereQ.Finger.centered
