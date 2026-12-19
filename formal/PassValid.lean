import PassCores

/-!
# Validity and reference-scale margins of the two stationary systems
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments.Pass
open Tubes (J Section Width)
open Sleeves (Straight Euclidean Port)
open WallSwitch (Sign Ambient Wall)

variable {u : U} {L e c η q : ℝ} {f : Map} {C : Ambient} {x : S}
    {k : WallSwitch.Signs} {i : Fin 3} {j : J} {p : P} {z : Section}

theorem near_slot (hL : 0 < L) (i : Fin 3) (hp : ‖p‖ ≤ WallSwitch.rim L) :
    6*L ≤ ‖slot L i.succ p‖ :=
  (WallSwitch.site_bounds hL (i:=i) (p:=WallSwitch.site L i p)
    (by rwa [WallSwitch.locate_site])).1

theorem slot_unique (hL : 0 < L) {i j : J} {r : P} (hp : ‖p‖ ≤ WallSwitch.rim L)
    (hr : ‖r‖ ≤ WallSwitch.rim L) (he : slot L i p = slot L j r) : i = j ∧ p = r := by
  have h : i = j := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have hh := near_slot hL j hr
        rw [← he,slot_first] at hh
        unfold WallSwitch.rim at hp
        linarith
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hh := near_slot hL i hp
        rw [he,slot_first] at hh
        unfold WallSwitch.rim at hr
        linarith
      | succ j =>
        have hi : ‖WallSwitch.locate L i (slot L i.succ p)‖ ≤ WallSwitch.rim L := by
          rwa [slot_next,WallSwitch.locate_site]
        have hj : ‖WallSwitch.locate L j (slot L j.succ r)‖ ≤ WallSwitch.rim L := by
          rwa [slot_next,WallSwitch.locate_site]
        rw [← he] at hj
        exact congrArg Fin.succ (WallSwitch.unique_site hL hi hj)
  subst j
  exact ⟨rfl,(slot_chart L i).inj he⟩

theorem foot_smooth (x : S) (L : ℝ) (j : J) :
    ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ (WallSwitch.patch x ∘ slot L j) :=
  (param_smooth x).comp (((slot_chart L j).smooth.add contDiff_const).contMDiff)

theorem tube_chart (C : Ambient) (x : S) (L : ℝ) (ha : Sign e)
    (hk : WallSwitch.Good k) (j : J) : WallSwitch.Chart ((kit C x L ha k).tube j) :=
  C.forward.comp (raw_chart L ha hk j)

theorem foot_rank (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) (hp : ‖p‖ < WallSwitch.rim L) :
    Injective (fderiv ℝ (f ∘ (kit C x L ha k).foot j) p) := by
  let K := kit C x L ha k
  have he : f ∘ K.foot j =ᶠ[𝓝 p] K.tube j ∘ Prod.mk (K.stop j) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact (kit_base H ha hk j hq.le).symm
  have hi : WallSwitch.Chart (Prod.mk (K.stop j) : P → Section) :=
    WallSwitch.Chart.of_inverse (r:=Prod.snd) (contDiff_const.prodMk contDiff_id) contDiff_snd
      (fun _ => rfl)
  change Injective (fderiv ℝ (f ∘ K.foot j) p)
  rw [he.fderiv_eq]
  exact ((tube_chart C x L ha hk j).comp hi).rank p

theorem valid (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k) :
    Valid u f (kit C x L ha k) := by
  have hL := H.positive
  refine {
    stop_pos := fun j => hL.trans_le (stop_bounds hL j).1
    rim_pos := fun _ => WallSwitch.rim_pos hL
    smooth_foot := foot_smooth x L
    regular_foot := fun j _ hp => foot_rank H ha hk j hp
    disjoint := fun _ _ _ _ hp hr he =>
      slot_unique hL hp hr (WallSwitch.patch_injective x he)
    smooth := fun j => (tube_chart C x L ha hk j).smooth
    rank := fun j _ _ => (tube_chart C x L ha hk j).rank _
    base := fun j _ hp => kit_base H ha hk j hp
    straight := ?_
    center := ?_
    clear := ?_
    away := axis_ne C x hL ha hk
    inside := fun z => (axis_wall H ha hk z).1
    compatible := compatible H ha hk }
  · refine ⟨L/20,by positivity,fun j => ⟨port L ha hk j,euclidean hL ha hk j,?_⟩⟩
    intro z hq hv
    exact straight C x hL ha hk j (by linarith) (by linarith)
  · rw [kit_center]
    exact (H.segment (WallSwitch.stage_end hL ha).bound).2.1
  intro y hy
  rw [kit_center] at hy
  have he := (H.segment (WallSwitch.stage_end hL ha).bound).2.2.mp ⟨y,hy⟩
  rcases ha with rfl|rfl <;> linarith

theorem sized (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k) :
    Sized u f (kit C x L ha k) (seam L) L := by
  have hL := H.positive
  refine ⟨hL,fun j => (stop_bounds hL j).1,?_,?_,?_,?_,old_clear H ha,?_,reserved H ha⟩
  · intro j
    change 3*Tubes.rad L j + L/10 < stop L j + Tubes.shift L j
    linarith [Tubes.rad_hi hL j,(Tubes.shift_bound hL j).1,(stop_bounds hL j).1]
  · intro j
    change 2*Tubes.rad L j < L/10
    linarith [Tubes.rad_hi hL j]
  · intro _
    change L/10 < 2*(L/10)
    linarith
  · exact fun j => ⟨port L ha hk j,euclidean hL ha hk j,fun _ => straight C x hL ha hk j⟩
  · exact fun _ _ hq => end_clear C x hL ha hk hq

theorem fits (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k) :
    Fits (kit C x L ha k) (seam L) := (sized H ha hk).fits

end SphereQ.Attachments.Pass
end
