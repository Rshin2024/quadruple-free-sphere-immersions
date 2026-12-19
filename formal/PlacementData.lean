import PlacementMargins

/-! # From scale-independent positions to actual tube data -/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Placement TubesAt Width FootGerm Data Layout Core)
open Sleeves (Straight Euclidean Port)

variable {u : U} {F : Movie} {K : ℝ → Kit} {d R j : Width} {r L t : ℝ}

/-- Keep the exact fields, so that changing the speed along the axes
does not depend on any of the witnesses used to build the tubes. -/
structure Realizes (K : ℝ → Kit) (d R j : Width) (D : Data F u L) : Prop where
  stop : D.stop = d
  rim : D.rim = R
  join : D.join = j
  tube : D.tube = fun i t => (K t).tube i
  foot : D.foot = fun i t => (K t).foot i
  room : D.ambient = fun t => (K t).room

theorem layouts {d R j : Width}
    (hj : ∀ i, 0 < j i ∧ j i < d i ∧ j i < R i) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ B : Layout L, B.stop = d ∧ B.rim = R ∧ B.join = j := by
  have he : ∀ᶠ L in 𝓝 (0:ℝ), ∀ i, L < j i ∧ L < d i - j i := by
    apply eventually_all.mpr
    intro i
    exact (gt_mem_nhds (hj i).1 : ∀ᶠ L in 𝓝 (0:ℝ), L < j i).and
      (gt_mem_nhds (sub_pos.mpr (hj i).2.1))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he] with L hL h
  change 0 < L at hL
  refine ⟨⟨hL,d,j,R,fun i => (h i).1.le.trans (hj i).2.1.le,?_,?_,fun i => (hj i).2.2⟩,
    rfl,rfl,rfl⟩
  · intro i
    linarith [(h i).2,Tubes.rad_hi hL i,(Tubes.shift_bound hL i).1]
  · intro i
    linarith [(h i).1,Tubes.rad_hi hL i]

def includeCore (h : 0 < L) {k : Kit} (he : k.stop = d) (c : Core L d) :
    Stations k.stop := by
  refine ⟨c.val,?_⟩
  rw [he]
  exact ⟨lt_of_lt_of_le (by positivity : 0 < L/20) c.property.1,c.property.2⟩

theorem includeCore_injective (h : 0 < L) {k : Kit} (he : k.stop = d) :
    Injective (includeCore h he) := fun _ _ h' => Subtype.ext (congrArg (fun v : Stations k.stop => v.val) h')

theorem Sweep.realize (h : Sweep u F K d R) (hf : Regular F) (hu : IsOpen u)
    (hj : ∀ i, 0 < j i ∧ j i < d i ∧ j i < R i) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ D : Data F u L, Realizes K d R j D := by
  obtain ⟨r,hr,hc⟩ := h.collar
  have hport (i : J) (t : ℝ) :
      ∃ T : Port, t ∈ I → Euclidean (direction i) T ∧
        ∀ z : Section, |z.1| ≤ r → ‖z.2‖ ≤ r →
          (K t).tube i z = (K t).room.toWorld (T z) := by
    by_cases ht : t ∈ I
    · obtain ⟨T,hT⟩ := hc _ ht i
      exact ⟨T,fun _ => hT⟩
    exact ⟨(hc 0 ⟨le_rfl,zero_le_one⟩ i).choose,fun ht' => (ht ht').elim⟩
  choose T hT using hport
  filter_upwards [layouts hj,h.end_clear,h.reserved hu,
    eventually_nhdsWithin_of_eventually_nhds (h.old hf),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with L hB hs hu' ho hl
  obtain ⟨B,rfl,rfl,rfl⟩ := hB
  have hp := B.positive
  refine ⟨{
    toLayout := B
    foot := fun i t => (K t).foot i
    foot_cont := fun i => (h.foot i).continuous
    foot_sep := ?_
    inverse := fun _ ht i _ he => h.germ hf ht i he
    tube := fun i t => (K t).tube i
    smooth := h.smooth
    rank := ?_
    base := ?_
    ambient := fun t => (K t).room
    read_cont := h.local_map.continuous
    port := T
    axial := fun _ ht i => axial (hT i _ ht).1
    euclidean := fun _ ht i => (hT i _ ht).1.length
    straight := ?_
    old_clear := ho
    end_clear := hs
    inside := ?_
    reserved := hu'
    compatible := ?_ },rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro t ht i p j q h1 h2
    rw [← (h.common t ht).2] at h1 h2
    exact (h.valid t ht).disjoint i p j q h1 h2
  · intro t ht i q hq
    apply (h.valid t ht).rank
    rw [(h.common t ht).1]
    exact ⟨le_trans (by positivity) hq.1,hq.2⟩
  · intro t ht i p he
    rw [← (h.common t ht).1,← (h.common t ht).2] at *
    exact (h.valid t ht).base _ _ he
  · intro t ht i z hq hv
    exact (hT i t ht).2 z (abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩) (by linarith)
  · intro t ht i q hq
    exact (h.valid t ht).inside (includeCore hp (h.common t ht).1 ⟨(i,q),hq⟩)
  · intro t ht
    exact (h.valid t ht).compatible.restrict injective_id
      (includeCore_injective hp (h.common t ht).1)

theorem Realizes.walk {D : Data F u L} (h : Realizes K d R j D)
    (he : (K t).stop = d ∧ (K t).rim = R) (a η : ℝ) :
    D.walk t a (fun _ => η) = (K t).apply (F t) j a η := by
  unfold Tubes.Data.walk Tubes.Data.feet Tubes.Data.solids Kit.apply
  rw [h.foot,h.tube,h.stop,h.join,h.rim,he.1,he.2]

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Sweep.realize
