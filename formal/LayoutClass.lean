import LayoutChange

/-! # Independence of the longitudinal and source cuts -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core Fit Ready Safe)

variable {u : U} {f : Map} {K : Kit} {k e j : Width} {x y : Classes u}

theorem recut_joined (h : Valid u f K) (hf : Good u f) (hu : IsOpen u)
    (hk : Fits K k) (he : Shorter K.stop e) (hj : Fits (K.recut e) j) (hle : j ≤ k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      Joined u (K.apply f k L η) ((K.recut e).apply f j L η) := by
  have ha := Tubes.static_allowed hf
  have hB := layouts (d:=e) (R:=K.rim) (j:=j) hj
  filter_upwards [h.stationary.realize ha.regular hu (j:=k) hk,hB] with L hD hb
  obtain ⟨D,hd⟩ := hD
  obtain ⟨B,hs,hr,hj'⟩ := hb
  obtain ⟨r,h₁,h₂⟩ := Tubes.uniform D ha.regular hu
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds h₁),eventually_nhdsWithin_of_eventually_nhds B.fit_eventually] with η hη hl hfit
  apply hd.joined_change hf (h₂ (fun _ => η) (fun _ => ⟨hη,hl⟩)) _ hle
  refine ⟨by rw [← hs];exact B.long,by rw [hd.stop];exact fun i => (he i).2,?_⟩
  intro i
  rw [hd.rim,← hr,← hs,← hj']
  exact hfit i hη

theorem Represents.recut (hx : Represents u f K k x)
    (h : Valid u f K) (hf : Good u f) (hu : IsOpen u)
    (hk : Fits K k) (he : Shorter K.stop e) (hj : Fits (K.recut e) j) (hle : j ≤ k) :
    Represents u f (K.recut e) j x := by
  filter_upwards [recut_joined h hf hu hk he hj hle,hx] with L hL h₁
  filter_upwards [hL,h₁] with η hη h₂
  exact h₂.transport hη

theorem Represents.move_join (hx : Represents u f K k x)
    (h : Valid u f K) (hf : Good u f) (hu : IsOpen u)
    (hk : Fits K k) (hj : Fits K j) (hle : j ≤ k) :
    Represents u f K j x := by
  have hh : Shorter K.stop K.stop := fun i => ⟨h.stop_pos i,le_rfl⟩
  simpa only [Kit.recut_same] using
    hx.recut h hf hu hk hh (by rw [Kit.recut_same]; exact hj) hle

theorem same_kit (hx : Represents u f K k x) (hy : Represents u f K j y)
    (h : Valid u f K) (hf : Good u f) (hu : IsOpen u) (hk : Fits K k) (hj : Fits K j) :
    x = y := by
  let l : Width := fun i => min (k i) (j i)
  have hl : Fits K l := fun i =>
    ⟨lt_min (hk i).1 (hj i).1,(min_le_left _ _).trans_lt (hk i).2.1,
      (min_le_left _ _).trans_lt (hk i).2.2⟩
  exact (hx.move_join h hf hu hk hl (fun _ => min_le_left _ _)).unique
    (hy.move_join h hf hu hj hl (fun _ => min_le_right _ _))

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Represents.recut
#print axioms SphereQ.Attachments.same_kit
