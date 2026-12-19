import ZoomSweep

/-!
# Reduction to unit-station transport

Cut the two systems to a common short station, normalize the transport
problem, and undo the change of units on its solution. Only then choose
the final meridian join. The comparison uses exact end maps and is
independent of any scaling law for the meridian formula.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open WallSwitch (Ambient)
variable {u : U} {f g : Map} {F : Movie} {K N : Kit} {j k d R : Width} {M : ℝ → Kit}
  {s r t : ℝ} {a : Y}

theorem shared_stop (h : Valid u f K) (h' : Valid u g N) :
    ∃ s > (0:ℝ), Shorter K.stop (fun _ => s) ∧ Shorter N.stop (fun _ => s) := by
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, s < K.stop i ∧ s < N.stop i :=
    eventually_all.mpr (fun i => (gt_mem_nhds (h.stop_pos i) : ∀ᶠ s in 𝓝 (0:ℝ), s < K.stop i).and
      (gt_mem_nhds (h'.stop_pos i)))
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,h₁⟩ := (hp.and
    (eventually_nhdsWithin_of_eventually_nhds hh)).exists
  exact ⟨s,hs,fun i => ⟨hs,(h₁ i).1.le⟩,fun i => ⟨hs,(h₁ i).2.le⟩⟩

theorem trace_good (h : Trace u f K.center g N.center) : Good u f ∧ Good u g := by
  obtain ⟨G,_,hG,_,h0,_,h1,_,_⟩ := h
  exact ⟨h0 ▸ hG.good 0,h1 ▸ hG.good 1⟩

theorem matched (hn : NormalizedTransport a) (h : Valid {a}ᶜ f K) (h' : Valid {a}ᶜ g N)
    (hal : Aligned f K g N) (hj : Fits K j) (hk : Fits N k)
    {x y : Classes ({a}ᶜ : U)} (hx : Represents {a}ᶜ f K j x)
    (hy : Represents {a}ᶜ g N k y) (ht : Trace {a}ᶜ f K.center g N.center) : x = y := by
  obtain ⟨hf,hg⟩ := trace_good ht
  obtain ⟨s,hs,hd,hd'⟩ := shared_stop h h'
  let d : Width := fun _ => s
  have hv : Valid {a}ᶜ f (K.recut d) := h.recut hd
  have hv' : Valid {a}ᶜ g (N.recut d) := h'.recut hd'
  have hm := hal.recut h h' hd hd'
  obtain ⟨G,M,r,hr,hG,hM,h0,h1,hb0,hb1,hp0,hp1⟩ :=
    common_sweep hn hv hv' hf hg hm hs rfl rfl ht
  let l := fun i => min (min (j i) (k i)) (min s r / 2)
  have hL (i : J) : 0 < l i ∧ l i ≤ j i ∧ l i ≤ k i ∧ l i < s ∧ l i < r := by
    have hu : l i ≤ min (j i) (k i) := min_le_left _ _
    have ht : l i < min s r := (min_le_right _ _).trans_lt (half_lt_self (lt_min hs hr))
    exact ⟨lt_min (lt_min (hj i).1 (hk i).1) (half_pos (lt_min hs hr)),
      hu.trans (min_le_left _ _),hu.trans (min_le_right _ _),lt_min_iff.mp ht⟩
  have hK : Fits (K.recut d) l := fun i =>
    ⟨(hL i).1,(hL i).2.2.2.1,(hL i).2.1.trans_lt (hj i).2.2⟩
  have hN : Fits (N.recut d) l := fun i =>
    ⟨(hL i).1,(hL i).2.2.2.1,(hL i).2.2.1.trans_lt (hk i).2.2⟩
  have hu : IsOpen ({a}ᶜ : U) := isClosed_singleton.isOpen_compl
  have hx' := hx.recut h hf hu hj hd hK (fun i => (hL i).2.1)
  have hy' := hy.recut h' hg hu hk hd' hN (fun i => (hL i).2.2.1)
  have hv0 : Valid {a}ᶜ f (M 0) := h0 ▸ hM.valid 0 ⟨le_rfl,zero_le_one⟩
  have hv1 : Valid {a}ᶜ g (M 1) := h1 ▸ hM.valid 1 ⟨zero_le_one,le_rfl⟩
  have hfit (t : ℝ) (hc : t ∈ I) : Fits (M t) l := by
    obtain ⟨h₁,h₂⟩ := hM.common t hc
    unfold Fits
    rw [h₁,h₂]
    exact fun i => ⟨(hL i).1,(hL i).2.2.2⟩
  have hM0 := hM.common 0 ⟨le_rfl,zero_le_one⟩
  have hM1 := hM.common 1 ⟨zero_le_one,le_rfl⟩
  have hu0 := hfit 0 ⟨le_rfl,zero_le_one⟩
  have hu1 := hfit 1 ⟨zero_le_one,le_rfl⟩
  have hr0 : Represents {a}ᶜ f (M 0) l x := by
    apply same_region hv hv0 hK hu0 hM0.1.symm hb0.symm _ hx'
    intro i p _ he
    rw [hM0.2] at he
    exact (hp0 i p he.le).symm
  have hr1 : Represents {a}ᶜ g (M 1) l y := by
    apply same_region hv' hv1 hN hu1 hM1.1.symm hb1.symm _ hy'
    intro i p _ he
    rw [hM1.2] at he
    exact (hp1 i p he.le).symm
  apply hM.transport hG hu hu0
  · rwa [h0]
  · rwa [h1]

theorem NormalizedTransport.like (hn : NormalizedTransport a)
    (h : Valid {a}ᶜ f K) (h' : Valid {a}ᶜ g N) (he : Like f K g N)
    (hj : Fits K j) (hk : Fits N k)
    {x y : Classes ({a}ᶜ : U)} (hx : Represents {a}ᶜ f K j x)
    (hy : Represents {a}ᶜ g N k y) (ht : Trace {a}ᶜ f K.center g N.center) : x = y := by
  obtain ⟨hf,hg⟩ := trace_good ht
  obtain ⟨N',k',hN,hk',hy',hc,hal⟩ := align h h' hf.imm hg.imm hk hy he
  exact matched hn h hN hal hj hk' hx hy' (by rwa [hc])

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.matched
#print axioms SphereQ.Attachments.NormalizedTransport.like
