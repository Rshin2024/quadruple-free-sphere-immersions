import MountProfile

/-!
# The exact spherical part of a mounted disk

The cut is very close to the south pole in normalized coordinates.
The inverse calculation below provides a genuine source point of the
disk over any point of the uncut spherical part.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks MarkedProfile
open TestSpheres (Pt z orientation)
open MarkedBendBridge (rearRadius rear_bounds rear_spherical)
open scoped ContDiff

def cut := MarkedTips.cut 1 width

theorem cut_bounds : 0 < cut ∧ cut < 1 ∧ 1 - cut ^ 2 ≤ (1/1000:ℝ)^2 := by
  norm_num [cut,MarkedTips.cut,width]

variable {s R : ℝ} {p : Plane} {X Y Z : Pt}

theorem raw_one (b : Bool) (p : Plane) : raw b 1 p = seat b 1 (revolve shell p) := by
  rw [raw,rod_one]

theorem raw_axial (b : Bool) (p : Plane) : (raw b 1 p).1 = 10 - shell.w ‖p‖ := by
  rw [raw_one]
  change 10*1 - _ = _
  rw [mul_one]
  rfl

theorem rear_relation (b : Bool) (hp : ‖p‖ ≤ 3) :
    (raw b 1 p).2.1 ^ 2 + (raw b 1 p).2.2 ^ 2 =
      rearRadius 1 width (9 - (raw b 1 p).1) ^ 2 := by
  have hr : ‖(revolve shell p).1‖ = rearRadius 1 width (shell.w ‖p‖ - 1) :=
    (shell_profile.image_radius (by linarith : ‖p‖ ≤ 4)).trans
      (sizes.rear ⟨norm_nonneg _,hp⟩)
  rw [raw_axial,show 9 - (10 - shell.w ‖p‖) = shell.w ‖p‖ - 1 by ring,
    ← hr,plane_norm,raw_one]
  simp only [seat,mul_pow,(orient b).sq,one_mul]

theorem base_axial (b : Bool) (hp : ‖p‖ ≤ 4) (hl : 3 ≤ ‖p‖) :
    (raw b 1 p).1 ≤ width := by
  rw [raw_axial]
  have hm := shell_profile.monotone (show (3:ℝ) ∈ Icc (0:ℝ) 4 by norm_num) ⟨norm_nonneg _,hp⟩ hl
  have hx : 10 - width ≤ shell.w 3 := sizes.cylindrical.2
  linarith

def capRegion (Z : Pt) : Prop := 9 - Z.1 ≤ cut
def unitTip (Z : Pt) : Prop := Z.2.1 ^ 2 + Z.2.2 ^ 2 + (Z.1-9)^2 = 1

theorem cap_relation {b : Bool} (hp : ‖p‖ ≤ 4) (hc : capRegion (raw b 1 p)) :
    unitTip (raw b 1 p) := by
  have hh := (raw_control b (s := 1) (by norm_num) hp).1.2
  unfold capRegion at hc
  have h3 : ‖p‖ ≤ 3 := by
    by_contra! h
    have hu := base_axial b hp h.le
    unfold width at hu
    linarith [cut_bounds.2.1]
  have hq : 0 ≤ (1:ℝ)^2 - (9 - (raw b 1 p).1)^2 := by
    nlinarith [cut_bounds.2.1,mul_nonneg
      (show 0 ≤ 10 - (raw b 1 p).1 by linarith)
      (show 0 ≤ (raw b 1 p).1 - 8 by linarith [cut_bounds.2.1])]
  rw [unitTip,rear_relation b h3,rear_spherical (by norm_num) sizes.width hc,Real.sq_sqrt hq]
  ring

theorem narrow_rear {b : Bool} (hp : ‖p‖ ≤ 3) (hc : ¬capRegion (raw b 1 p)) :
    |(raw b 1 p).2.1| ≤ 1/1000 ∧ |(raw b 1 p).2.2| ≤ 1/1000 := by
  have h := (rear_bounds (δ := 1) (q := 9-(raw b 1 p).1) (by norm_num)
    sizes.width.le (le_of_not_ge hc)).2
  rw [← rear_relation b hp] at h
  unfold width at h
  constructor <;> apply abs_le_of_sq_le_sq _ (by norm_num) <;>
    linarith [sq_nonneg (raw b 1 p).2.1,sq_nonneg (raw b 1 p).2.2]

theorem raw_onto (b : Bool) (h : unitTip Z) (hc : capRegion Z) :
    ∃ p : Plane, ‖p‖ ≤ 3 ∧ raw b 1 p = Z := by
  have hz : 8 ≤ Z.1 ∧ Z.1 ≤ 10 := by
    unfold unitTip at h
    constructor <;> nlinarith [sq_nonneg Z.2.1,sq_nonneg Z.2.2]
  obtain ⟨t,ht,he⟩ := sizes.reaches (w := 10-Z.1)
    ⟨by linarith,by unfold width; linarith⟩
  change shell.w t = 10 - Z.1 at he
  let v := WallSwitch.vec (orientation b * Z.2.1,Z.2.2)
  have hr : shell.R t = rearRadius 1 width (shell.w t-1) := sizes.rear ht
  rw [he,show 10-Z.1-1 = 9-Z.1 by ring,rear_spherical (by norm_num) sizes.width hc] at hr
  have hv : ‖v‖ ^ 2 = shell.R t ^ 2 := by
    have hq : (1:ℝ)^2 - (9-Z.1)^2 = Z.2.1^2 + Z.2.2^2 := by
      unfold unitTip at h
      linarith
    rw [hr,hq,Real.sq_sqrt (by positivity),plane_norm]
    simp only [v,WallSwitch.vec_zero,WallSwitch.vec_one,mul_pow,(orient b).sq,one_mul]
  obtain ⟨p,hp,eq⟩ := revolve_surjective_fiber shell_profile
    (t := t) ⟨ht.1,by linarith [ht.2]⟩ v hv
  refine ⟨p,hp.trans_le ht.2,?_⟩
  rw [raw_one,eq,he]
  simp [seat,v,(orient b).mul]

def embed (i : Fin 5) (R : ℝ) (Z : Pt) : Pt :=
  (z i + R*Z.2.1,z i ^ 2 + R*Z.2.2,-z i ^ 3 + R*(Z.1-9))

def decode (i : Fin 5) (R : ℝ) (X : Pt) : Pt :=
  (9 + (X.2.2 + z i ^ 3)/R,(X.1-z i)/R,(X.2.1-z i ^ 2)/R)

theorem embed_decode (i : Fin 5) (h : rangeR R) (X : Pt) : embed i R (decode i R X) = X := by
  have hn := h.pos.ne'
  apply Prod.ext
  · dsimp [embed,decode]; field_simp; ring
  apply Prod.ext <;> dsimp [embed,decode] <;> field_simp <;> ring

theorem embed_radius (i : Fin 5) (R : ℝ) (Z : Pt) :
    TestSpheres.sq (embed i R Z - TestSpheres.center (z i)) =
      R ^ 2 * (Z.2.1 ^ 2 + Z.2.2 ^ 2 + (Z.1-9)^2) := by
  simp only [embed,TestSpheres.sq,TestSpheres.center,Prod.fst_sub,Prod.snd_sub]
  ring

theorem decode_tip {i : Fin 5} (hR : rangeR R)
    (hx : TestSpheres.sq (X - TestSpheres.center (z i)) = R^2) : unitTip (decode i R X) := by
  have he := embed_radius i R (decode i R X)
  rw [embed_decode i hR,hx] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hR.pos.ne')
  exact he.symm.trans (mul_one _).symm

theorem cap_image (i : Fin 5) (b : Bool) (hR : rangeR R) (hc : capRegion Z) :
    shift i (turn b (warp i R Z)) = box (embed i R Z) := by
  have hz : 8 ≤ Z.1 := by unfold capRegion at hc; linarith [cut_bounds.2.1]
  have hw : 1 ≤ (warp i R Z).1 := by
    change 1 ≤ height i R Z.1
    rw [height_high (by linarith)]
    nlinarith [hR.2,hR.pos,(H_bounds i).1]
  have hg : gain R Z.1 = R := by rw [gain,gate_after (by linarith)]; ring
  rw [turn_high b hw]
  have hin : Function.Injective unbox := Function.LeftInverse.injective box_unbox
  apply hin
  rw [shift_unbox,unbox_box]
  simp only [warp,lift,expand,Function.comp_apply,embed,hg,
    height_high (by linarith : 5 ≤ Z.1),H]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp; ring))

end Mount
