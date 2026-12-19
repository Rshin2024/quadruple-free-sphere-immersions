import PlacementSized

/-!
# The class of an assembly for all sufficiently small parameters

There is no limiting surface in the definition. Every representative
used in the proof has strictly positive widths and tip radii.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small)

variable {u : U} {f : Map} {K : Kit} {j : Width} {L r a : ℝ} {x y : Classes u}

theorem small_eventually (hr : 0 < r) (ha : a ∈ Ioc 0 L) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Small L r a (fun _ => η) := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr),eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < a/1000000 by linarith [ha.1]))] with η hη he ht
  exact ⟨ha,fun _ => ⟨hη,he⟩,fun _ => ht.le⟩

theorem small_range (hL : 0 < L) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc 0 L := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hL)] with a ha h; exact ⟨ha,h.le⟩

theorem Realizes.constant_class {D : Data (fun _ => f) u L}
    (h : Realizes (fun _ => K) K.stop K.rim j D)
    (hf : Good u f) (hu : IsOpen u) :
    ∃ x : Classes u, ∀ a ∈ Ioc 0 L, ∀ᶠ η in 𝓝[>] (0:ℝ), At u (K.apply f j a η) x := by
  have hF := Tubes.static_allowed hf
  obtain ⟨r,hr,hs⟩ := Tubes.threshold D hF.regular hu
  obtain ⟨W,hw⟩ := Tubes.small_exists hr (right_mem_Ioc.mpr D.positive)
  have hj := Tubes.interpolate D hF hs hw hw
  obtain ⟨G,hG,h0,_⟩ := hj
  obtain ⟨x,hx⟩ := At.exists (u:=u) (f:=D.walk 0 L W)
    (by rw [← h0];exact hG.good _)
  refine ⟨x,fun a ha => ?_⟩
  filter_upwards [small_eventually hr ha] with η hη
  have he := h.walk (t:=1) ⟨rfl,rfl⟩ a η
  rw [← he]
  exact hx.transport (Tubes.interpolate D hF hs hw hη)

theorem Valid.represents (h : Valid u f K) (hf : Good u f) (hu : IsOpen u) (hj : Fits K j) :
    ∃ x : Classes u, Represents u f K j x := by
  obtain ⟨_,D,hD⟩ :=
    (h.stationary.realize (Tubes.static_allowed hf).regular hu (j:=j) hj).exists
  obtain ⟨x,hx⟩ := hD.constant_class hf hu
  exact ⟨x,(small_range D.positive).mono hx⟩

theorem Sized.original_class (s : Sized u f K j L) (h : Valid u f K)
    (hf : Good u f) (hu : IsOpen u) (hx : Represents u f K j x) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), At u (K.apply f j L η) x := by
  obtain ⟨D,hD⟩ := s.realize h hf
  obtain ⟨z,hz⟩ := hD.constant_class hf hu
  have hy : Represents u f K j z := (small_range D.positive).mono hz
  rw [hx.unique hy]
  exact hz L (right_mem_Ioc.mpr s.positive)

theorem Sized.identify (s : Sized u f K j L) (h : Valid u f K)
    (hf : Good u f) (hu : IsOpen u)
    (he : ∀ᶠ η in 𝓝[>] (0:ℝ), At u (K.apply f j L η) x) :
    Represents u f K j x := by
  obtain ⟨z,hz⟩ := h.represents hf hu s.fits
  obtain ⟨_,h₁,h₂⟩ := (he.and (s.original_class h hf hu hz)).exists
  rwa [h₁.unique h₂ (Joined.refl h₁.good)]

variable {F : Movie} {A : ℝ → Kit} {d R : Width}

theorem Sweep.transport (h : Sweep u F A d R) (hf : Allowed u F) (hu : IsOpen u)
    (hj : Fits (A 0) j) (hx : Represents u (F 0) (A 0) j x)
    (hy : Represents u (F 1) (A 1) j y) : x = y := by
  have h0 := h.common 0 ⟨le_rfl,zero_le_one⟩
  have h1 := h.common 1 ⟨zero_le_one,le_rfl⟩
  unfold Fits at hj
  rw [h0.1,h0.2] at hj
  obtain ⟨L,D,hD⟩ := (h.realize hf.regular hu hj).exists
  obtain ⟨r,hr,hs⟩ := Tubes.threshold D hf.regular hu
  obtain ⟨a,ha,hx',hy'⟩ := ((small_range D.positive).and (hx.and hy)).exists
  obtain ⟨η,hη,hx'',hy''⟩ := ((small_eventually hr ha).and (hx'.and hy')).exists
  apply hx''.unique hy''
  rw [← hD.walk h0,← hD.walk h1]
  exact Tubes.interpolate D hf hs hη hη

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Valid.represents
#print axioms SphereQ.Attachments.Sized.identify
#print axioms SphereQ.Attachments.Sweep.transport
