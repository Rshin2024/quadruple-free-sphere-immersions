import TubeAttach

/-!
# Bounds on individual pieces of a moving insertion

Before the elbow the whole radial equation is exact. The non-flat part
of a return has transverse radius at most twice its width. The remaining
annulus, which can be much wider than this, is parametrized in the old
source disk.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


open MarkedBendBridge (rearRadius rear_cylindrical cut_lt_cylinder elbow_bounds)
open MarkedRound (rear_bound arg axial arg_right beyond_right)

variable {L : ℝ} {i : J} {W : Width} {p : P} {z : Section}

def Shape (L : ℝ) (W : Width) (i : J) (z : Section) : Prop :=
  -(shift L i) ≤ z.1 ∧
  ‖z.2‖^2 = rearRadius (rad L i) (W i) (z.1 + shift L i - rad L i)^2

namespace Layout
variable (D : Layout L) (h : Fit D W)
include h

theorem sec_shape (hp : ‖p‖ ≤ D.rim i) (hl : (D.sec W i p).1 ≤ D.stop i/10) :
    Shape L W i (D.sec W i p) := by
  have H := (h i).2
  have hm := D.valid h i
  have ht : ‖p‖ ≤ D.join i := by
    by_contra! hh
    have h1 := hm.monotone ⟨H.jpos.le,hh.le.trans hp⟩ ⟨norm_nonneg _,hp⟩ hh.le
    have h2 : D.stop i + shift L i - W i ≤ (D.profile W i).w (D.join i) := H.cylindrical.2
    change (D.profile W i).w ‖p‖ - shift L i ≤ _ at hl
    linarith [D.long i,(h i).1.2,D.positive]
  obtain ⟨hq,hr⟩ := D.sec_bounds h hp
  refine ⟨hq.1,?_⟩
  rw [hr]
  change _ = rearRadius _ _ ((D.profile W i).w ‖p‖ - shift L i + shift L i - _) ^ 2
  rw [sub_add_cancel]
  exact congrArg (fun x : ℝ => x^2) (H.rear ⟨norm_nonneg _,ht⟩)

theorem sec_onto (hz : Shape L W i z) (hq : z.1 ≤ D.stop i/10) :
    ∃ p, ‖p‖ < D.rim i ∧ D.sec W i p = z := by
  have H := (h i).2
  obtain ⟨r,hr,hw⟩ := H.reaches (w:=z.1 + shift L i)
    ⟨by linarith [hz.1],by linarith [D.long i,(h i).1.2,D.positive]⟩
  have h' : r < D.rim i := hr.2.trans_lt (D.upper i)
  have hh : ‖z.2‖^2 = (D.profile W i).R r ^ 2 := by
    rw [hz.2]
    exact congrArg (fun u : ℝ => u^2) (by rw [profile,meridian,H.rear hr,hw])
  obtain ⟨p,hp,hp'⟩ := revolve_surjective_fiber (D.valid h i) ⟨hr.1,h'.le⟩ z.2 hh
  refine ⟨p,hp.trans_lt h',?_⟩
  change ((revolve (D.profile W i) p).2-shift L i,(revolve (D.profile W i) p).1) = z
  rw [hp']
  exact Prod.ext ((congrArg (fun q => q - shift L i) hw).trans (add_sub_cancel_right _ _)) rfl

theorem sec_head (hp : ‖p‖ ≤ D.rim i) (hl : (D.sec W i p).1 ≤ D.stop i/10) :
    ‖(D.sec W i p).2‖ ≤ L/100 := by
  have H := (h i).2
  have hη : W i ∈ Icc 0 (rad L i) := ⟨H.width.le,by linarith [H.thin,H.pos]⟩
  apply le_trans _ (rad_hi D.positive i)
  apply le_of_sq_le_sq _ H.pos.le
  rw [(D.sec_shape h hp hl).2]
  exact rear_bound H.pos hη _

theorem sec_station_flat (hl : D.join i + W i ≤ ‖p‖) :
    (D.sec W i p).1 = D.stop i := by
  have H := (h i).2
  have hh := H.depth_late (t:=‖p‖) (by linarith [H.room.2.1,H.width])
  rw [axial,beyond_right _ _ (arg_right H.width hl)] at hh
  exact (congrArg (fun q => q - shift L i) hh).trans (add_sub_cancel_right _ _)

theorem flare_bound (hp : ‖p‖ ≤ D.rim i)
    (h1 : D.join i ≤ ‖p‖) (h2 : ‖p‖ ≤ D.join i + W i) :
    ‖(D.sec W i p).2‖ ≤ 2*W i := by
  have H := (h i).2
  let a := arg (W i) (D.join i) ‖p‖
  have ha : a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h1) H.width.le,(div_le_one H.width).mpr (by linarith)⟩
  have hh : D.join i + W i * a = ‖p‖ := by
    unfold a arg
    rw [mul_div_cancel₀ _ H.width.ne',add_sub_cancel]
  have hx : (D.profile W i).R ‖p‖ = MarkedBendBridge.elbowRadius (W i) a :=
    hh ▸ (H.elbow ha).1
  rw [(D.sec_bounds h hp).2,hx]
  exact (elbow_bounds 0 H.width.le ha).2.1

theorem sec_thin (hp : ‖p‖ ≤ D.rim i) (h1 : L/20 ≤ (D.sec W i p).1)
    (h2 : ‖p‖ ≤ D.join i + W i) : ‖(D.sec W i p).2‖ ≤ 2*W i := by
  rcases le_total (D.join i) ‖p‖ with hh|hh
  · exact D.flare_bound h hp hh h2
  have H := (h i).2
  have heq : (D.profile W i).R ‖p‖ =
      rearRadius (rad L i) (W i) ((D.profile W i).w ‖p‖ - rad L i) :=
    H.rear ⟨norm_nonneg _,hh⟩
  have hc := (cut_lt_cylinder H.pos H.width).2
  change L/20 ≤ (D.profile W i).w ‖p‖ - shift L i at h1
  rw [(D.sec_bounds h hp).2,heq,rear_cylindrical H.pos H.width
    (by linarith [rad_hi D.positive i,(shift_bound D.positive i).1,D.positive])]
  linarith [H.width]

theorem sec_thin_of_lt (hp : ‖p‖ ≤ D.rim i) (h1 : L/20 ≤ (D.sec W i p).1)
    (h2 : (D.sec W i p).1 < D.stop i) : ‖(D.sec W i p).2‖ ≤ 2*W i := by
  apply D.sec_thin h hp h1
  by_contra! hh
  exact h2.ne (D.sec_station_flat h hh.le)

end Layout

theorem shape_cylinder {η : ℝ} (hL : 0 < L) (hη : ChartMovie.widthOK L η)
    (hW : W i = η) (hq : L/25 ≤ z.1) :
    Shape L W i z ↔ ‖z.2‖ = η := by
  have hr := rad_pos hL i
  have hc := (cut_lt_cylinder hr hη.1).2
  have hp := (shift_bound hL i).1
  rw [Shape,hW,rear_cylindrical hr hη.1 (by linarith [rad_hi hL i]),
    and_iff_right (by linarith),sq_eq_sq₀ (norm_nonneg _) hη.1.le]

end SphereQ.Tubes
end
