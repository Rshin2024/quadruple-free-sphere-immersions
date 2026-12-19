import LayoutClass

/-!
# Recutting on an unchanged outer annulus

The attachment is compared pointwise on the original sphere. Two systems
may use different radii for their charts and different extensions of the
foot charts away from their common disks.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core Fit Ready Safe)

variable {u : U} {f : Map} {K N : Kit} {k e j : Width} {z : S} {p : P}
  {i : J} {a η : ℝ} {x y : Classes u}

def Kit.onDisk (K : Kit) (j : Width) (a η : ℝ) (i : J) :=
  Tubes.disk K.tube a K.stop j (fun _ => η) i

theorem Kit.off (h : ∀ i p, ‖p‖ < K.rim i → K.foot i p ≠ z) :
    K.apply f j a η z = f z := by
  have he : ¬∃ l, Tubes.AtFoot K.foot K.rim z l :=
    fun ⟨l,hl⟩ => h l.1 l.2 hl.1 hl.2
  simp only [Kit.apply,Tubes.attach,Tubes.coding,dif_neg he]

theorem Valid.on_foot (h : Valid u f K) (hp : ‖p‖ < K.rim i) (j : Width) (a η : ℝ) :
    K.apply f j a η (K.foot i p) = K.onDisk j a η i p := by
  have he : ∃ l, Tubes.AtFoot K.foot K.rim (K.foot i p) l := ⟨(i,p),hp,rfl⟩
  obtain ⟨h1,h2⟩ := h.disjoint _ _ _ _ he.choose_spec.1.le hp.le he.choose_spec.2
  have hi : he.choose = (i,p) := Prod.ext h1 h2
  simp only [Kit.apply,Tubes.attach,Tubes.coding,dif_pos he,hi,Kit.onDisk]

def FitAt (K : Kit) (j : Width) (a η : ℝ) : Prop :=
  ∀ i, MarkedRound.Sizes (Tubes.rad a i) η (j i) (K.stop i + Tubes.shift a i) (K.rim i)

theorem Fits.eventually (h : Fits K j) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), FitAt K j a η := by
  filter_upwards [layouts (d:=K.stop) (R:=K.rim) (j:=j) h] with a hB
  obtain ⟨B,hs,hr,hj⟩ := hB
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    B.fit_eventually] with η hη he
  unfold FitAt
  rw [← hs,← hr,← hj]
  exact fun i => (he i hη).2

theorem Valid.flat (h : Valid u f K) (hf : FitAt K j a η)
    (hp : ‖p‖ ≤ K.rim i) (hl : j i + 2*η ≤ ‖p‖) :
    K.onDisk j a η i p = f (K.foot i p) := by
  let M := Tubes.meridian a K.stop j (fun _ => η) i
  have hR : MarkedProfile.revolve M p = (p,K.stop i + Tubes.shift a i) :=
    Prod.ext (MarkedProfile.radial_identity ((hf i).flat hl).1) ((hf i).flat hl).2
  have he : Tubes.parameters a K.stop j (fun _ => η) i p = (K.stop i,p) := by
    change ((MarkedProfile.revolve M p).2 - _,(MarkedProfile.revolve M p).1) = _
    rw [hR];simp
  rw [Kit.onDisk,Tubes.disk,he,h.base i p hp]

theorem Valid.off_core (h : Valid u f K) (hf : FitAt K j a η)
    (hx : ∀ i p, ‖p‖ < j i + 2*η → K.foot i p ≠ z) :
    K.apply f j a η z = f z := by
  by_cases he : ∃ i p, ‖p‖ < K.rim i ∧ K.foot i p = z
  · obtain ⟨i,p,hp,rfl⟩ := he
    rw [h.on_foot hp, h.flat hf hp.le (le_of_not_gt fun h' => hx i p h' rfl)]
  exact Kit.off (fun i p hp e => he ⟨i,p,hp,e⟩)

theorem same_region (h : Valid u f K) (h' : Valid u f N)
    (hk : Fits K j) (hn : Fits N j)
    (hd : K.stop = N.stop) (ht : K.tube = N.tube)
    (he : ∀ i p, ‖p‖ < K.rim i → ‖p‖ < N.rim i → K.foot i p = N.foot i p)
    (hx : Represents u f K j x) : Represents u f N j x := by
  filter_upwards [hk.eventually,hn.eventually,hx] with a h1 h2 h3
  filter_upwards [h1,h2,h3] with η h₁ h₂ h₃
  have ee : K.apply f j a η = N.apply f j a η := by
    funext z
    by_cases hy : ∃ i p, ‖p‖ < j i + 2*η ∧ K.foot i p = z
    · obtain ⟨i,p,hp,rfl⟩ := hy
      have ht₁ := hp.trans (h₁ i).rim
      have ht₂ := hp.trans (h₂ i).rim
      rw [h.on_foot ht₁,he i p ht₁ ht₂,h'.on_foot ht₂,Kit.onDisk,Kit.onDisk,hd,ht]
    rw [h.off_core h₁ (fun i p hp e => hy ⟨i,p,hp,e⟩)]
    symm
    apply h'.off_core h₂
    intro i p hp e
    exact hy ⟨i,p,hp,(he i p (hp.trans (h₁ i).rim) (hp.trans (h₂ i).rim)).trans e⟩
  rwa [← ee]

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.same_region
