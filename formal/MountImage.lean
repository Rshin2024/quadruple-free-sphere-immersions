import MountTip

/-!
# Separation and exact image of an arm

A disk is either fully extended with its specified sphere radius, or
in the small-radius contraction at which it stays inside its own thin
descending region. In the open part of the experiment containing all
multiple events the full sphere equations are necessary and sufficient.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks MarkedProfile
open WallSwitch (Chart vec wall distSq)
open TestSpheres (Pt Param z orientation tube lowerRegion residual radiusSq)
open scoped ContDiff

def Main (X : Pt) := ¬lowerRegion X ∧ -500 < X.2.2

structure Shape (q : Param) (i : Fin 5) (R s : ℝ) : Prop where
  radius : rangeR R
  weight : s ∈ Icc (0:ℝ) 1
  state : (s = 1 ∧ R^2 = radiusSq q (z i)) ∨ R = 1/100

variable {s R : ℝ} {p : Plane} {q : Param} {X Y Z : Pt} {i : Fin 5}

theorem tube_of_turn (i : Fin 5) (b : Bool) (hz : Z.1 ≤ 2000)
    (hy : |Z.2.1| ≤ 1/4) (hw : |Z.2.2| ≤ 1/4) :
    tube i (unbox (shift i (turn b Z))) := by
  rw [shift_unbox]
  simp only [tube,add_sub_cancel_left,turn_last]
  rcases turn_control b Z with h|⟨h1,h2⟩
  · rw [h]
    exact ⟨hy,hw,by linarith⟩
  · exact ⟨by linarith,hw,by linarith [(abs_le.mp h1).2]⟩

private theorem transverse_bound (hR : rangeR R) {x y A : ℝ} (hy : |y| ≤ A) :
    |gain R x * y| ≤ R*A := by
  have h := gain_bounds hR x
  rw [abs_mul,abs_of_nonneg (by linarith [h.1] : 0 ≤ gain R x)]
  exact mul_le_mul h.2 hy (abs_nonneg _) hR.pos.le

theorem short_tube (i : Fin 5) (b : Bool) (hs : s ∈ Icc (0:ℝ) 1) (hp : ‖p‖ ≤ 4) :
    tube i (unbox (arm i b (1/100) s p)) := by
  obtain ⟨ha,hb,hc⟩ := raw_control b hs hp
  have hR : rangeR (1/100) := by norm_num [rangeR]
  apply tube_of_turn
  · change height i (1/100) (raw b s p).1 ≤ 2000
    linarith [(height_range hR i ha).2,(H_bounds i).2]
  · exact (transverse_bound hR hb).trans (by norm_num)
  · exact (transverse_bound hR hc).trans (by norm_num)

theorem rear_tube (i : Fin 5) (b : Bool) (hR : rangeR R) (hp : ‖p‖ ≤ 4)
    (hc : ¬capRegion (raw b 1 p)) : tube i (unbox (arm i b R 1 p)) := by
  apply tube_of_turn
  · change height i R (raw b 1 p).1 ≤ 2000
    have hl : (raw b 1 p).1 ≤ 9 := by
      unfold capRegion at hc
      linarith [cut_bounds.1]
    have h := (height_strict hR i).monotone hl
    rw [height_high (by norm_num : (5:ℝ) ≤ 9)] at h
    linarith [(H_bounds i).2]
  all_goals
    rcases le_total ‖p‖ 3 with h|h
    · obtain ⟨ha,hb⟩ := narrow_rear h hc
      have hbnd : R*(1/1000) ≤ 1/4 := by linarith [hR.2]
      first
      | exact (transverse_bound hR ha).trans hbnd
      | exact (transverse_bound hR hb).trans hbnd
    · have ht : (raw b 1 p).1 ≤ 2 := (base_axial b hp h).trans (by norm_num [width])
      have hg : gain R (raw b 1 p).1 = 1/100 := by rw [gain,gate_before ht]; ring
      obtain ⟨_,ha,hb⟩ := raw_control b (s := 1) (by norm_num) hp
      simp only [warp,lift,expand,Function.comp_apply,hg,abs_mul]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/100)]
      linarith

theorem Shape.image (h : Shape q i R s) (b : Bool) (hp : ‖p‖ ≤ 4) :
    residual q (unbox (arm i b R s p)) (z i) = 0 ∨ tube i (unbox (arm i b R s p)) := by
  rcases h.state with ⟨rfl,he⟩|rfl
  · by_cases hc : capRegion (raw b 1 p)
    · left
      have ht := cap_relation hp hc
      unfold unitTip at ht
      rw [arm,cap_image i b h.radius hc,unbox_box,TestSpheres.residual_distance,
        embed_radius,ht,mul_one,he,sub_self]
    exact .inr (rear_tube i b h.radius hp hc)
  exact .inr (short_tube i b h.weight hp)

theorem decoded_cap (hR : rangeR R) (ht : unitTip Z)
    (hm : ¬lowerRegion (embed i R Z)) : capRegion Z := by
  by_contra hn
  unfold capRegion at hn
  have hsq : Z.2.1 ^ 2 + Z.2.2 ^ 2 ≤ (1/1000:ℝ)^2 := by
    unfold unitTip at ht
    have hg := pow_le_pow_left₀ cut_bounds.1.le (le_of_not_ge hn) 2
    linarith [cut_bounds.2.2]
  have hy : |Z.2.1| ≤ 1/1000 :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg Z.2.2]) (by norm_num)
  have hw : |Z.2.2| ≤ 1/1000 :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg Z.2.1]) (by norm_num)
  have hb {y : ℝ} (h : |y| ≤ 1/1000) : |R*y| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos hR.pos]
    exact (mul_le_mul hR.2 h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply hm
  apply TestSpheres.tube_lower (i := i)
  simp only [tube,embed,add_sub_cancel_left]
  exact ⟨hb hy,hb hw,by
    linarith [mul_nonpos_of_nonneg_of_nonpos hR.pos.le
      (show Z.1-9 ≤ 0 by linarith [cut_bounds.1]),(TestSpheres.z_pow i).2.1]⟩

theorem arm_onto (b : Bool) (hR : rangeR R) (he : R^2 = radiusSq q (z i))
    (hm : Main X) (hx : residual q X (z i) = 0) :
    ∃ p : Plane, ‖p‖ ≤ 3 ∧ arm i b R 1 p = box X := by
  rw [TestSpheres.residual_distance,sub_eq_zero,← he] at hx
  have ht := decode_tip hR hx
  have hc := decoded_cap (i := i) hR ht (by rw [embed_decode i hR]; exact hm.1)
  obtain ⟨p,hp,hz⟩ := raw_onto b ht hc
  exact ⟨p,hp,by rw [arm,hz,cap_image i b hR hc,embed_decode i hR]⟩

theorem arm_bound (i : Fin 5) (b : Bool) (hR : rangeR R) (hs : s ∈ Icc (0:ℝ) 1)
    (hp : ‖p‖ ≤ 4) : distSq 0 (arm i b R s p) ≤ 3000^2 := by
  obtain ⟨hx,hy,hz⟩ := raw_control b hs hp
  let Q := warp i R (raw b s p)
  have hu : |Q.1| ≤ 2200 := by
    rw [abs_le]
    change -(2200:ℝ) ≤ height i R (raw b s p).1 ∧ height i R (raw b s p).1 ≤ 2200
    have h := height_range hR i hx
    constructor <;> linarith [hR.2,(H_bounds i).2]
  have hv : |Q.2.1| ≤ 520 := (transverse_bound hR hy).trans (by linarith [hR.2])
  have hw : |Q.2.2| ≤ 520 := (transverse_bound hR hz).trans (by linarith [hR.2])
  have hturn : |(turn b Q).1| ≤ 2200 ∧ |(turn b Q).2.1| ≤ 520 := by
    rcases turn_control b Q with h|⟨h1,h2⟩
    · rw [h]; exact ⟨hu,hv⟩
    exact ⟨by linarith,by linarith⟩
  have hv' : |z i + (turn b Q).2.1| ≤ 600 := by
    rw [abs_le]
    have hb := abs_le.mp hturn.2
    constructor <;> linarith [TestSpheres.z_bounds i]
  have hw' : |z i ^ 2 + (turn b Q).2.2| ≤ 600 := by
    rw [turn_last,abs_le]
    have hb := abs_le.mp hw
    have he := pow_le_pow_left₀ (TestSpheres.z_pos i).le (TestSpheres.z_bounds i).2 2
    constructor <;> linarith [sq_nonneg (z i)]
  have hs1 {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
    sq_le_sq.mpr (h.trans (le_abs_self _))
  change (0 + (turn b Q).1 - 0)^2 + (z i + (turn b Q).2.1)^2 +
    (z i ^ 2 + (turn b Q).2.2)^2 ≤ (3000:ℝ)^2
  linarith [hs1 hturn.1,hs1 hv',hs1 hw']

theorem common_main (hu : q.1 ≤ 1) (hv : |q.2| ≤ 1/1000)
    {j : Fin 5} (hij : i ≠ j)
    (hi : residual q X (z i) = 0) (hj : residual q X (z j) = 0) : Main X := by
  refine ⟨fun h => hij (TestSpheres.no_lower_double hv h hi hj),?_⟩
  by_contra! h
  exact (TestSpheres.outside_box hu hv (.inl (by linarith)) i).ne' hi

end Mount
