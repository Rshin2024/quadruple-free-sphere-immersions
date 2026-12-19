import TubeTips

/-!
# Exact fibres in the protected ball

The cut is made strictly inside the supplied straight charts. The
uniform bounds on the bend exclude every unintended visit to the ball
by the rest of the tube. The base annulus is treated in old coordinates.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L a t : ℝ} {F : Movie} {u : U} {W : Width} {i : J}
    {p r : P} {X : Y} {x : S}

def Data.insideBall (D : Data F u L) (t : ℝ) (X : Y) : Prop :=
  normSq ((D.ambient t).toLocal X) ≤ (L/12)^2

theorem Data.not_old (D : Data F u L) (ht : t ∈ Icc (0:ℝ) 1) (x : S) :
    ¬ D.insideBall t (F t x) := (D.old_clear t ht x).not_ge

namespace Safe
variable {D : Data F u L} (H : Safe D a W)

theorem arm_base (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i)
    (hq : (H.atSec i p).1 = D.stop i) :
    D.arm t a W i p = F t (D.foot i t (H.atSec i p).2) := by
  have hv : ‖(H.atSec i p).2‖ < D.rim i := H.layout.sec_radius H.fit hp
  rw [H.arm_eq]
  exact (congrArg (D.tube i t) (show H.atSec i p = (D.stop i,(H.atSec i p).2) from
    Prod.ext hq rfl)).trans (D.base t ht i _ hv.le)

theorem chart_formula (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ D.rim i)
    (hq : (H.atSec i p).1 < L/10) :
    D.arm t a W i p = (D.ambient t).toWorld (D.port i t (H.atSec i p)) := by
  obtain ⟨hq',hv⟩ := H.early hp hq
  exact D.straight t ht i _ hq' hv

theorem tip_inside (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ D.rim i)
    (hq : (H.atSec i p).1 ≤ L/20) : D.insideBall t (D.arm t a W i p) := by
  have hl : (H.atSec i p).1 < L/10 := by linarith [D.positive]
  have hq' : -(L/20) ≤ (H.atSec i p).1 :=
    (show -(L/20) ≤ -(shift a i) by linarith [(shift_bound H.size.1 i).2,H.size.2,D.positive]).trans
      (H.section_bounds hp).1
  have hv : ‖(H.atSec i p).2‖ ≤ L/100 :=
    (H.near_size hp hl.le).trans (by linarith [H.size.2])
  rw [Data.insideBall,H.chart_formula ht hp hl,(D.ambient t).left,D.euclidean t ht]
  nlinarith only [sq_le_sq' hq' hq,(sq_le_sq₀ (norm_nonneg _) (by linarith [D.positive])).mpr hv,
    sq_nonneg L]

include H in
theorem in_target (ht : t ∈ Icc (0:ℝ) 1) (hf : ∀ x, F t x ∈ u)
    (hp : ‖p‖ < D.rim i) : D.arm t a W i p ∈ u := by
  rcases le_total (H.atSec i p).1 (L/20) with h|h
  · have hh := D.reserved t ht _ (H.tip_inside ht hp.le h)
    rwa [(D.ambient t).right] at hh
  have hq := (H.section_bounds hp.le).2
  rcases hq.lt_or_eq with hg|hg
  · exact (H.ready.regular t ht i _ ⟨h,hq⟩ _ (H.section_thin hp.le h hg)).2.1
  rw [H.arm_base ht hp hg]
  exact hf _

theorem inner_station (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i)
    (hx : D.insideBall t (D.arm t a W i p)) :
    (H.atSec i p).1 < L/10 := by
  by_contra! h
  have hq := (H.section_bounds hp.le).2
  rcases hq.lt_or_eq with hg|hg
  · have h1 : L/20 ≤ (H.atSec i p).1 := by linarith [D.positive]
    have hb := (H.ready.regular t ht i _ ⟨h1,hq⟩ _ (H.section_thin hp.le h1 hg)).2.2
    exact (hb.resolve_left (not_lt.mpr h)).not_ge hx
  rw [H.arm_base ht hp hg] at hx
  exact D.not_old ht _ hx

theorem inner_value (ht : t ∈ Icc (0:ℝ) 1) (hp : ‖p‖ < D.rim i)
    (hx : D.insideBall t X) (he : D.arm t a W i p = X) :
    D.port i t (H.atSec i p) = (D.ambient t).toLocal X := by
  have hh := H.inner_station ht hp (he.symm ▸ hx)
  rw [← he,H.chart_formula ht hp.le hh,(D.ambient t).left]

include H in
theorem inner_injective (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ‖p‖ < D.rim i) (hr : ‖r‖ < D.rim i) (hx : D.insideBall t X)
    (he : D.arm t a W i p = X) (he' : D.arm t a W i r = X) : p = r :=
  H.layout.sec_inject H.fit hp.le hr.le ((D.port i t).injective
    ((H.inner_value ht hp hx he).trans (H.inner_value ht hr hx he').symm))

include H in
theorem inner_iff (ht : t ∈ Icc (0:ℝ) 1) (hx : D.insideBall t X) (i : J) :
    (∃ p, ‖p‖ < D.rim i ∧ D.arm t a W i p = X) ↔
      incidence a W ((D.ambient t).toLocal X) i := by
  constructor
  · rintro ⟨p,hp,he⟩
    rw [← H.inner_value ht hp hx he,D.port_iff ht]
    exact H.near_shape hp.le (H.inner_station ht hp (he.symm ▸ hx)).le
  let Z := (D.port i t).symm ((D.ambient t).toLocal X)
  have hZ : D.port i t Z = (D.ambient t).toLocal X := (D.port i t).apply_symm_apply _
  have hn : Z.1^2 + ‖Z.2‖^2 ≤ (L/12)^2 := by
    rw [← D.euclidean t ht i Z,hZ]; exact hx
  have hq : Z.1 ≤ L/12 :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hn) (by linarith [D.positive])
  intro hh
  rw [← hZ,D.port_iff ht] at hh
  obtain ⟨p,hp,h⟩ := H.layout.sec_onto H.fit hh
    (show Z.1 ≤ D.stop i/10 by linarith [D.long i,D.positive])
  have h' : (H.atSec i p).1 < L/10 := by
    change (H.layout.sec W i p).1 < _
    rw [h]
    linarith [D.positive]
  refine ⟨p,hp,?_⟩
  rw [H.chart_formula ht hp.le h',show H.atSec i p = Z from h,hZ,(D.ambient t).right]

include H in
theorem walk_inside (ht : t ∈ Icc (0:ℝ) 1) (hf : ∀ x, F t x ∈ u) (x : S) :
    D.walk t a W x ∈ u := by
  cases h : D.tag t x with
  | none => rw [D.outside a W h]; exact hf _
  | some z =>
    obtain ⟨i,p⟩ := z
    rw [D.inside_disk a W h]
    exact H.in_target ht hf (D.some_tag h).1

end Safe
end SphereQ.Tubes
end
