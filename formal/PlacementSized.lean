import PlacementData

/-! # Comparison at an already prescribed positive scale -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout)
open Sleeves (Straight Euclidean Port)

structure Sized (u : U) (f : Map) (K : Kit) (j : Width) (L : ℝ) : Prop where
  positive : 0 < L
  long : ∀ i, L ≤ K.stop i
  room : ∀ i, 3*Tubes.rad L i + j i < K.stop i + Tubes.shift L i
  lower : ∀ i, 2*Tubes.rad L i < j i
  upper : ∀ i, j i < K.rim i
  straight : ∀ i, ∃ T : Port, Euclidean (direction i) T ∧
    ∀ z : Section, |z.1| < L/10 → ‖z.2‖ < L/10 → K.tube i z = K.room.toWorld (T z)
  old_clear : ∀ x, (L/12)^2 < normSq (K.room.toLocal (f x))
  end_clear : ∀ i q, q ∈ Icc (L/10) (K.stop i) →
    (L/12)^2 < normSq (K.room.toLocal (K.tube i (q,0)))
  reserved : ∀ X, normSq X ≤ (L/12)^2 → K.room.toWorld X ∈ u

variable {u : U} {f : Map} {K : Kit} {j : Width} {L : ℝ}

theorem Sized.fits (s : Sized u f K j L) : Fits K j := by
  intro i
  refine ⟨by linarith [s.lower i,Tubes.rad_pos s.positive i],?_,s.upper i⟩
  have h := s.room i
  unfold Tubes.rad Tubes.shift at h
  split at h <;> linarith [s.positive]

theorem Sized.realize (s : Sized u f K j L) (h : Valid u f K) (hf : Good u f) :
    ∃ D : Data (fun _ => f) u L, Realizes (fun _ => K) K.stop K.rim j D := by
  choose T hT using s.straight
  refine ⟨{
    toLayout := ⟨s.positive,K.stop,j,K.rim,s.long,s.room,s.lower,s.upper⟩
    foot := fun i _ => K.foot i
    foot_cont := fun i => (h.smooth_foot i).continuous.comp continuous_snd
    foot_sep := fun _ _ => h.disjoint
    inverse := fun _ ht i _ he => h.stationary.germ (Tubes.static_allowed hf).regular ht i he
    tube := fun i _ => K.tube i
    smooth := fun i => (h.smooth i).comp contDiff_snd
    rank := ?_
    base := fun _ _ => h.base
    ambient := fun _ => K.room
    read_cont := K.room.inverse_smooth.continuous.comp continuous_snd
    port := fun i _ => T i
    axial := fun _ _ i => axial (hT i).1
    euclidean := fun _ _ i => (hT i).1.length
    straight := fun _ _ i z he => (hT i).2 z (abs_lt.mpr he)
    old_clear := fun _ _ => s.old_clear
    end_clear := fun _ _ => s.end_clear
    inside := fun _ _ i q he => h.inside (includeCore s.positive rfl ⟨(i,q),he⟩)
    reserved := fun _ _ => s.reserved
    compatible := fun _ _ => h.compatible.restrict injective_id
      (includeCore_injective s.positive rfl) },rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro _ _ i q hq
  exact h.rank i q ⟨(div_pos s.positive (by norm_num : (0:ℝ)<20)).le.trans hq.1,hq.2⟩

end SphereQ.Attachments
end
