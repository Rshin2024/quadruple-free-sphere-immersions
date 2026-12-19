import AxisBuild
import ZoomData

/-!
# Complete normalized transport

All four tubes are assembled over the same perturbed immersion. Their
positions, axes and feet move over the full closed time interval. The
end solid charts agree on their original domains, and the source charts
agree on one common closed disk about each foot.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet Solid)
open Sleeves (Straight Output)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

def assembled (Q : ℝ → Ambient) (a : Feet) (r : ℝ) (B : Solid) (t : ℝ) : Kit where
  foot i := a i t
  tube i := B i t
  room := Q t
  stop _ := 1
  rim _ := r

variable {u : U} {f g : Map} {K N : Kit} {F G : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {D : Curves} {B : Solid}

namespace Built
variable (H : Built u f K g N G Q a r D B)

theorem along (H : Built u f K g N G Q a r D B) (ht : t ∈ I) :
    (assembled Q a r B t).axis = Route.onArc D t := by
  funext z
  have hy := (H.solid z.val.1).choose_spec.2
  exact hy.axis _ ht _ (Ioc_subset_Icc_self z.property)

theorem collar (H : Built u f K g N G Q a r D B) :
    ∃ b > (0:ℝ), ∀ t ∈ I, ∀ i, Straight (Q t) (direction i) b (B i t) := by
  choose δ hδ hb using H.solid
  have he : ∀ᶠ b in 𝓝 (0:ℝ), ∀ i, b < δ i :=
    eventually_all.mpr (fun i => gt_mem_nhds (hδ i))
  have hp : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb',he'⟩ := (hp.and (eventually_nhdsWithin_of_eventually_nhds he)).exists
  exact ⟨b,hb',fun _ ht i => straight_smaller ((hb i).straight _ ht) (he' i).le⟩

theorem valid (H : Built u f K g N G Q a r D B) (ha : FootPath K N a r)
    (ht : t ∈ I) : Valid u (G t) (assembled Q a r B t) := by
  choose δ _hδ hb using H.solid
  obtain ⟨d,hd,hh⟩ := H.collar
  refine ⟨fun _ => zero_lt_one,fun _ => ha.positive,fun i => ha.slice i t,
    fun i p hp => ha.regular (H.allowed.good t).imm ht i (p:=p) hp.le,
    ha.disjoint t ht,fun i => Sleeves.slice_smooth (hb i).smooth t,
    fun i => (hb i).rank t ht,fun i => (hb i).foot t ht,
    ⟨d,hd,hh t ht⟩,H.room t ht,H.misses t ht,?_,?_,?_⟩
  · rw [H.along ht]
    intro z
    exact H.different _ _ ht _ z.property
  · rw [H.along ht]
    intro z
    exact H.inside _ _ ht _ (Ioc_subset_Icc_self z.property)
  rw [H.along ht]
  exact H.consistent t ht

theorem sweep (H : Built u f K g N G Q a r D B) (h : Setup u f K g N F Q a r) :
    Sweep u G (assembled Q a r B) (fun _ => 1) (fun _ => r) :=
  ⟨fun _ => H.valid h.feet,fun _ _ => ⟨rfl,rfl⟩,
    h.feet.smooth,fun i => (H.solid i).choose_spec.2.smooth,
    h.rooms.world,h.rooms.local_map,H.collar⟩

end Built

theorem normalized_transport (z : Y) : NormalizedTransport z := by
  intro f g K N F Q hK hN hal h₀ h₁ hC
  obtain ⟨a,r,ha⟩ := foot_path hK hN hal.feet
  have H : Setup {z}ᶜ f K g N F Q a r := ⟨hK,hN,h₀,h₁,hC,ha⟩
  obtain ⟨v,hv⟩ := moving_velocity hK hN hal hC ha
  obtain ⟨G,D,B,hB⟩ := H.build hv
  exact ⟨G,assembled Q a r B,r,ha.positive,hB.allowed,hB.sweep H,hB.left,hB.right,
    funext fun i => (hB.solid i).choose_spec.2.left,
    funext fun i => (hB.solid i).choose_spec.2.right,ha.start,ha.finish⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.normalized_transport
