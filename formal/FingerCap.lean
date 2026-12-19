import FingerEnvelope
import Taper

/-! # Enclosures and rank of each positively scaled finger -/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger
open Tubes (Section)
open MarkedBendBridge (cylinder rearRadius rear_cylindrical elbow_bounds)
open MarkedRound (Sizes arg axial arg_right beyond_right)

def capsule (a w j d : ℝ) := surface (cap a w j d) a

variable {K : Shape} {a w j s d T : ℝ} {p : P} {m : Meridian}

theorem surface_rank (hm : Profile m a T) (s : ℝ) (hp : ‖p‖ ≤ T) :
    Injective (fderiv ℝ (surface m s) p) := by
  let c : P × ℝ → Section := fun v => (v.2-s,v.1)
  have hc : WallSwitch.Chart c :=
    WallSwitch.Chart.of_inverse (r:=fun v => (v.2,v.1+s))
      ((contDiff_snd.sub contDiff_const).prodMk contDiff_fst)
      (contDiff_snd.prodMk (contDiff_fst.add contDiff_const))
      (fun v => Prod.ext rfl (sub_add_cancel _ _))
  exact WallSwitch.rank_comp (hm.smooth hp) hc.smooth.contDiffAt
    (hm.full_rank hp) (hc.rank _)

theorem surface_inj (hm : Profile m a T) (s : ℝ) :
    InjOn (surface m s) (closedBall (0:P) T) := by
  intro p hp q hq he
  exact hm.disk_injective hp hq
    (Prod.ext (congrArg Prod.snd he) (sub_left_inj.mp (congrArg Prod.fst he)))

theorem surface_range (hm : Profile m a T) (hs : m.w T = d+s) (hp : ‖p‖ ≤ T) :
    (surface m s p).1 ∈ Icc (-s) d ∧
      ‖(surface m s p).2‖ = m.R ‖p‖ ∧ ‖(surface m s p).2‖ ≤ T := by
  have ht := (norm_nonneg p).trans hp
  have hh := hm.monotone ⟨norm_nonneg _,hp⟩ ⟨ht,le_rfl⟩ hp
  rw [hs] at hh
  refine ⟨?_,hm.image_radius hp,?_⟩
  · change m.w ‖p‖ - s ∈ _
    constructor <;> linarith [hm.depth_nonneg ⟨norm_nonneg _,hp⟩]
  change ‖(revolve m p).1‖ ≤ T
  rw [hm.image_radius hp]
  rcases hp.eq_or_lt with ht'|ht'
  · rw [ht',(hm.collar.self_of_nhds).1]
  rcases (norm_nonneg p).eq_or_lt with h0|h0
  · rw [← h0,hm.radius_zero]; exact ht
  exact (hm.bounds _ ⟨h0,ht'⟩).2.le

theorem capsule_flat (h : Sizes a w j (d+a) T) (hp : j+2*w ≤ ‖p‖) :
    capsule a w j d p = (d,p) := by
  have hu : (revolve (cap a w j d) p).1 = p := radial_identity (h.flat hp).1
  have hv : (revolve (cap a w j d) p).2 = d+a := (h.flat hp).2
  rw [capsule,surface,hu,hv,add_sub_cancel_right]

theorem flare (h : Sizes a w j (d+a) T) (hl : j ≤ ‖p‖) (hr : ‖p‖ ≤ j+w) :
    (cap a w j d).R ‖p‖ ≤ 2*w := by
  let c := arg w j ‖p‖
  have hc : c ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) h.width.le,(div_le_one h.width).mpr (by linarith)⟩
  have hh : j+w*c = ‖p‖ := by
    unfold c arg
    rw [mul_div_cancel₀ _ h.width.ne',add_sub_cancel]
  have heq : (cap a w j d).R ‖p‖ = MarkedBendBridge.elbowRadius w c :=
    hh ▸ (h.elbow hc).1
  rw [heq]
  exact (elbow_bounds 0 h.width.le hc).2.1

theorem fixed_depth (h : Sizes a w j (d+a) T) (hl : j+w ≤ ‖p‖) :
    (capsule a w j d p).1 = d := by
  have hh := h.depth_late (t:=‖p‖) (by linarith [h.room.2.1,h.width])
  rw [axial,beyond_right _ _ (arg_right h.width hl)] at hh
  exact (congrArg (fun q => q - a) hh).trans (add_sub_cancel_right _ _)

theorem capsule_envelope (h : Sizes a w j (K.stop+a) K.rim)
    (ha : a ≤ K.radius) (hw : w ≤ K.width) (hp : ‖p‖ ≤ K.rim) :
    K.Envelope (capsule a w j K.stop p) := by
  let z := capsule a w j K.stop p
  have hb : (cap a w j K.stop).w K.rim = K.stop+a := (h.flat h.rim.le).2
  obtain ⟨hz,hr,ht⟩ := surface_range h.round.profile hb hp
  change z.1 ∈ Icc (-a) K.stop at hz
  change ‖z.2‖ = (cap a w j K.stop).R ‖p‖ at hr
  rcases le_total ‖p‖ j with hj|hj
  · have he : ‖z.2‖ = rearRadius a w z.1 := hr.trans (h.rear ⟨norm_nonneg _,hj⟩)
    rcases le_total z.1 (cylinder a w) with hq|hq
    · left
      change z.1^2 + ‖z.2‖^2 ≤ _
      rw [he]
      exact (MarkedTaper.splice_envelope h.pos h.width h.thin ⟨hz.1,hq⟩).trans
        ((sq_le_sq₀ h.pos.le K.positive.le).mpr ha)
    rw [rear_cylindrical h.pos h.width hq] at he
    exact .inr ⟨⟨(MarkedTaper.positive_cylinder h.pos h.width h.thin).le.trans hq,
      hz.2⟩,.inl (he.trans_le (by linarith [K.wpos]))⟩
  rcases le_total (j+w) ‖p‖ with hl|hl
  · have he : z.1 = K.stop := fixed_depth h hl
    exact .inr ⟨⟨K.stop_pos.le.trans_eq he.symm,hz.2⟩,.inr ⟨he,ht⟩⟩
  have hmon := h.round.profile.monotone ⟨h.jpos.le,by linarith [h.rim,h.width]⟩
    ⟨norm_nonneg _,hp⟩ hj
  have h0 : 0 ≤ z.1 := by
    change 0 ≤ (cap a w j K.stop).w ‖p‖-a
    unfold cap
    linarith [h.cylindrical.2,h.stem,h.jpos,h.pos]
  exact .inr ⟨⟨h0,hz.2⟩,.inl ((hr.trans_le (flare h hj hl)).trans
    (by linarith))⟩

end SphereQ.Finger
end
#print axioms SphereQ.Finger.capsule_envelope
