import ZoomData
import OrientationKit

/-!
# Uniform changes of longitudinal and transverse units

Scaling the longitudinal variable, the transverse disk and the moving
room coordinates by the same factor keeps the port equations exact.
The set of physical axes and their incidences are unchanged.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width)
open WallSwitch (Ambient)
variable {u : U} {f g : Map} {F : Movie} {K N : Kit} {j k d R : Width} {M : ℝ → Kit}
  {s r t : ℝ} {a : Y}

def dilate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) : E →L[ℝ] E :=
  s • ContinuousLinearMap.id ℝ E

theorem dilate_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (x : E) :
    dilate E s x = s • x := rfl

theorem dilate_inj (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s) :
    Injective (dilate E s) := smul_right_injective E hs.ne'

theorem dilate_lt {p : P} (hs : 0 < s) (hp : ‖p‖ < r/s) :
    ‖dilate P s p‖ < r := by
  rw [dilate_apply,norm_smul_of_nonneg hs.le,mul_comm]
  exact (lt_div_iff₀ hs).mp hp

theorem dilate_le {p : P} (hs : 0 < s) (hp : ‖p‖ ≤ r/s) :
    ‖dilate P s p‖ ≤ r := by
  rw [dilate_apply,norm_smul_of_nonneg hs.le,mul_comm]
  exact (le_div_iff₀ hs).mp hp

theorem dilate_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → Y} {x : E} (hs : 0 < s) (hh : ContDiff ℝ ∞ h)
    (hi : Injective (fderiv ℝ h (dilate E s x))) :
    Injective (fderiv ℝ (h ∘ dilate E s) x) := by
  rw [fderiv_comp _ (hh.differentiable (by simp) _) (dilate E s).differentiableAt,
    (dilate E s).fderiv]
  exact hi.comp (dilate_inj _ hs)

def zoomRoom (C : Ambient) (hs : 0 < s) : Ambient where
  toWorld := C.toWorld ∘ dilate Y s
  toLocal := dilate Y s⁻¹ ∘ C.toLocal
  smooth := C.smooth.comp (dilate Y s).contDiff
  inverse_smooth := (dilate Y s⁻¹).contDiff.comp C.inverse_smooth
  left := fun x => by
    simp only [comp_apply,C.left _,dilate_apply,inv_smul_smul₀ hs.ne']
  right := fun y => by
    simp only [comp_apply,dilate_apply,smul_inv_smul₀ hs.ne',C.right y]

def divide (d : Width) (s : ℝ) : Width := fun i => d i / s

def Kit.zoom (K : Kit) (hs : 0 < s) : Kit where
  foot i := K.foot i ∘ dilate P s
  tube i := K.tube i ∘ dilate Section s
  room := zoomRoom K.room hs
  stop := divide K.stop s
  rim := divide K.rim s

theorem Kit.zoom_center (K : Kit) (hs : 0 < s) : (K.zoom hs).center = K.center := by
  change K.room.toWorld (dilate Y s 0) = _
  rw [map_zero];rfl

def zoomStation (hs : 0 < s) (z : Stations (divide d s)) : Stations d :=
  ⟨(z.val.1,s*z.val.2),mul_pos hs z.property.1, by
    change s*z.val.2 ≤ d z.val.1
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp z.property.2⟩

theorem zoom_injective (hs : 0 < s) : Injective (zoomStation (d:=d) hs) := by
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg (fun z : Stations d => z.val.1) h)
    (mul_left_cancel₀ hs.ne' (congrArg (fun z : Stations d => z.val.2) h)))

theorem zoom_axis (K : Kit) (hs : 0 < s) :
    (K.zoom hs).axis = K.axis ∘ zoomStation hs := by
  funext z
  change K.tube z.val.1 (s • (z.val.2,(0:P))) = K.tube z.val.1 (s*z.val.2,0)
  simp

theorem zoom_straight (hs : 0 < s) (i : J)
    (h : Sleeves.Straight K.room (direction i) r (K.tube i)) :
    Sleeves.Straight (K.zoom hs).room (direction i) (r/s) ((K.zoom hs).tube i) := by
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T,hT,fun z hq hp => ?_⟩
  have hq' : |s*z.1| ≤ r := by
    rw [abs_mul,abs_of_pos hs,mul_comm]
    exact (le_div_iff₀ hs).mp hq
  change K.tube i (s • z) = K.room.toWorld (s • T z)
  rw [ht (s • z) hq' (dilate_le hs hp),map_smul]

theorem Valid.zoom (h : Valid u f K) (hf : Imm f) (hs : 0 < s) : Valid u f (K.zoom hs) := by
  refine {
    stop_pos := fun i => div_pos (h.stop_pos i) hs
    rim_pos := fun i => div_pos (h.rim_pos i) hs
    smooth_foot := fun i => (h.smooth_foot i).comp (dilate P s).contMDiff
    regular_foot := fun i _ hp => dilate_rank hs (hf.1.comp (h.smooth_foot i)).contDiff
      (h.regular_foot i _ (dilate_lt hs hp))
    disjoint := ?_
    smooth := fun i => (h.smooth i).comp (dilate Section s).contDiff
    rank := ?_
    base := ?_
    straight := ?_
    center := by rw [Kit.zoom_center];exact h.center
    clear := by rw [Kit.zoom_center];exact h.clear
    away := ?_
    inside := ?_
    compatible := ?_ }
  · intro i p j q hp hq h'
    obtain ⟨hi,he⟩ := h.disjoint i _ j _ (dilate_le hs hp) (dilate_le hs hq) h'
    exact ⟨hi,dilate_inj _ hs he⟩
  · intro i q hq
    apply dilate_rank hs (h.smooth i)
    rw [dilate_apply]
    change Injective (fderiv ℝ (K.tube i) (s*q,s • (0:P)))
    rw [smul_zero]
    exact h.rank i _ ⟨mul_nonneg hs.le hq.1,
      by rw [mul_comm]; exact (le_div_iff₀ hs).mp hq.2⟩
  · intro i p hp
    change K.tube i (s * (K.stop i / s),dilate P s p) = _
    rw [mul_div_cancel₀ _ hs.ne']
    exact h.base i _ (dilate_le hs hp)
  · obtain ⟨r,hr,hc⟩ := h.straight
    exact ⟨r/s,div_pos hr hs,fun i => zoom_straight hs i (hc i)⟩
  · rw [zoom_axis,Kit.zoom_center]
    exact fun z => h.away _
  · rw [zoom_axis]
    exact fun z => h.inside _
  · rw [zoom_axis]
    exact h.compatible.restrict injective_id (zoom_injective hs)

end SphereQ.Attachments
end
