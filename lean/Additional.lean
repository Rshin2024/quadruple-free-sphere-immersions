import Labels
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.Convex.PathConnected

/-!
# The three relative counts with an ordinary disk as test disk

We work in cyclic order (j,k,i). The triple uses disks j,k,4 and the
test disk is i. The fourth plane at the destination is a·X = 20√3 L.
For the reverse comparison replace a by -a, keeping σ defined on the
destination side. Normal vectors are rows. Their lengths may be changed
by positive factors.

The point classification uses the actual terminal disk images. We then
test the sides on explicit segments and evaluate the determinants of the
cooriented sphere and plane equations. The final algebra also allows
rotated and permuted frames. The topological invariance of the counts
for arbitrary relative movies is a separate assertion.
-/

noncomputable section
open Set Filter Topology MarkedDisks MarkedRound MarkedTips MarkedLabels
namespace MarkedAdditional

abbrev Signs (s : ℝ) : Prop := s = -1 ∨ s = 1
abbrev Signs3 (a : Fin 3 → ℝ) : Prop := ∀ i, Signs (a i)

variable {a e w : Fin 3 → ℝ} {L ε σ τ x y z s t : ℝ} {F : Frame}

def j : Fin 3 → Fin 3 := ![1,2,0]
def k : Fin 3 → Fin 3 := ![2,0,1]

def point (i : Fin 3) (x y z : ℝ) := cyclic i z x y

def innerPoint (i : Fin 3) (L x y z : ℝ) :=
  point i (L + x) (L + y) (L + z)

def m (L : ℝ) := pairCoord (L / 100) (L / 10000)
def r (L : ℝ) := Real.sqrt (freeSq (L / 100) (L / 10000))

def near (i : Fin 3) (L s : ℝ) := innerPoint i L (m L) (m L) (s * r L)

def far (i : Fin 3) (L : ℝ) (a : Fin 3 → ℝ) (s : ℝ) :=
  point i 0 0 (s * a i * level L)

def labelled (D : Family L) (a : Fin 3 → ℝ) (F : Frame) (ε : ℝ)
    (i : Fin 3) (X : Pt) :=
  normSq X ≤ (60*L)^2 ∧ retained D (j i) X ∧ retained D (k i) X ∧ completed a F L ε X

theorem point_surjective (i : Fin 3) (X : Pt) : ∃ x y z, X = point i x y z := by
  obtain ⟨u,v,b⟩ := X
  fin_cases i
  · exact ⟨v,b,u,rfl⟩
  · exact ⟨b,u,v,rfl⟩
  · exact ⟨u,v,b,rfl⟩

theorem point_inj (i : Fin 3) {u v b : ℝ} :
    point i x y z = point i u v b ↔ x = u ∧ y = v ∧ z = b := by
  fin_cases i <;> simp [point,cyclic,place] <;> tauto

theorem ball_iff (i : Fin 3) : inside L (innerPoint i L x y z) ↔
    sqLen x y z ≤ (L/3)^2 := by
  fin_cases i <;> simp [inside,innerPoint,point,cyclic,place,normSq,pole,sqLen,add_assoc,
    add_comm,add_left_comm]

theorem tip_iff (D : Family L) (i : Fin 3) :
    localTip D i x y z ↔ inside L (cyclic i (L+x) (L+y) (L+z)) ∧
      retained D i (cyclic i (L+x) (L+y) (L+z)) := by
  have hb := ball_iff (L:=L) (x:=y) (y:=z) (z:=x) i
  rw [show sqLen y z x = sqLen x y z by unfold sqLen; ring] at hb
  unfold localTip
  rw [← hb]
  exact and_congr_right fun h => (closed_source D i h).symm

theorem bubble_iff (ha : Signs3 a) (hL : 0 < L) :
    localBubble a F L ε x y z ↔ inside L (L+x,L+y,L+z) ∧ completed a F L ε (L+x,L+y,L+z) := by
  have hb := ball_iff (L:=L) (x:=x) (y:=y) (z:=z) 2
  unfold localBubble
  rw [← hb]
  apply and_congr_right
  intro h
  change inside L (L+x,L+y,L+z) at h
  have hn : ¬ annulus a L (L+x,L+y,L+z) := by
    rintro ⟨hh,hr⟩
    rw [annulus_sq ha hh] at hr
    linarith [inside_norm h,sq_pos_of_pos hL]
  rw [completed,or_iff_left hn]
  exact exists_congr fun _ => xyz_injective.eq_iff.symm

def rotatedBubble (a : Fin 3 → ℝ) (F : Frame) (L ε : ℝ) (i : Fin 3) : Patch :=
  fun x y z => inside L (innerPoint i L x y z) ∧ completed a F L ε (innerPoint i L x y z)

theorem rotated_good (ha : Signs3 a) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) :
    BubblePatch (L/10000) (rotatedBubble a F L ε i) := by
  intro x y z h
  have hl : BubblePatch (L/10000) (localBubble a F L ε) := localBubble_good ha hL he hF
  fin_cases i
  · change inside L (L+z,L+x,L+y) ∧ completed a F L ε (L+z,L+x,L+y) ↔ _
    rw [← bubble_iff ha hL,hl (x:=z) (y:=x) (z:=y) (by tauto)]
    unfold Bubble sqLen
    rw [add_assoc,add_comm (z^2)]
  · change inside L (L+y,L+z,L+x) ∧ completed a F L ε (L+y,L+z,L+x) ↔ _
    rw [← bubble_iff ha hL,hl (x:=y) (y:=z) (z:=x) (by tauto)]
    unfold Bubble sqLen
    rw [add_comm _ (x^2),← add_assoc]
  · change inside L (L+x,L+y,L+z) ∧ completed a F L ε (L+x,L+y,L+z) ↔ _
    exact (bubble_iff ha hL).symm.trans (hl h)

/-- No untrimmed or trimmed portions supply extra triples of these labels
in the ball. This statement is on the actual maps with their annulus. -/
theorem inside_iff (ha : Signs3 a) (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) :
    inside L (innerPoint i L x y z) ∧ labelled (family hL hw) a F ε i (innerPoint i L x y z) ↔
      TwoTipsBubble (L/100) (L/10000) x y z := by
  have hj : cyclic (j i) (L+x) (L+y) (L+z) = innerPoint i L x y z := by fin_cases i <;> rfl
  have hk : cyclic (k i) (L+y) (L+z) (L+x) = innerPoint i L x y z := by fin_cases i <;> rfl
  rw [← trimmed_two_bubble_iff (by positivity : 0 < L/100) (localTip_good hL hw (j i))
    (localTip_good hL hw (k i)) (rotated_good ha hL he hF i),tip_iff,tip_iff,hj,hk]
  unfold rotatedBubble labelled
  constructor
  · tauto
  · rintro ⟨⟨hb,hj'⟩,⟨_,hk'⟩,_,h4⟩
    exact ⟨hb,by linarith [inside_norm hb,sq_nonneg L],hj',hk',h4⟩

theorem axis_pair (D : Family L) (i : Fin 3) (ho : ¬ inside L (point i x y z)) :
    retained D (j i) (point i x y z) ∧ retained D (k i) (point i x y z) ↔ x = 0 ∧ y = 0 := by
  fin_cases i
  · exact (outside_pairs (x:=z) (y:=x) (z:=y) D ho).2.1
  · exact (outside_pairs (x:=y) (y:=z) (z:=x) D ho).2.2
  · exact (outside_pairs (x:=x) (y:=y) (z:=z) D ho).1

theorem pair_axis (i : Fin 3) (z : ℝ) : pair (point i 0 0 z) := by
  fin_cases i <;> simp [point,cyclic,place,pair]

theorem height_axis (i : Fin 3) (z : ℝ) : height a (point i 0 0 z) = a i * z := by
  fin_cases i <;> simp [point,cyclic,place,height]

theorem solve_height (ha : Signs3 a) (i : Fin 3) :
    height a (point i 0 0 z) = s * level L ↔ z = s * a i * level L := by
  rw [height_axis]
  rcases ha i with h|h <;> rw [h] <;> constructor <;> intro hh <;> linarith

/-- The initial three planes and the far point on the terminal annulus
are solved by the same equation at opposite levels. -/
theorem plane_iff (ha : Signs3 a) (i : Fin 3) (hs : Signs s) :
    normSq (point i x y z) ≤ (60*L)^2 ∧ x = 0 ∧ y = 0 ∧
      height a (point i x y z) = s * level L ↔ point i x y z = far i L a s := by
  rw [far,point_inj]
  constructor
  · rintro ⟨_,rfl,rfl,h⟩
    exact ⟨rfl,rfl,(solve_height ha i).mp h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨?_,rfl,rfl,(solve_height ha i).mpr rfl⟩
    have h : normSq (point i 0 0 (s * a i * level L)) = (s * a i * level L)^2 := by
      fin_cases i <;> simp [point,cyclic,place,normSq]
    rw [h,mul_pow,mul_pow,sign_sq ha,level_sq]
    rcases hs with rfl|rfl <;> linarith [sq_nonneg L]

theorem outside_iff (D : Family L) (ha : Signs3 a)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) (X : Pt) :
    ¬ inside L X ∧ labelled D a F ε i X ↔ X = far i L a 1 := by
  obtain ⟨x,y,z,rfl⟩ := point_surjective i X
  rw [← plane_iff ha i (Or.inr rfl : Signs 1),one_mul]
  constructor
  · rintro ⟨ho,hn,hj,hk,h4⟩
    obtain ⟨rfl,rfl⟩ := (axis_pair D i ho).mp ⟨hj,hk⟩
    rcases h4 with h|h
    · exact (no_axis ha D.positive he hF (pair_axis i z) h).elim
    exact ⟨hn,rfl,rfl,h.1⟩
  · rintro ⟨hn,rfl,rfl,hh⟩
    have ho := axis_outside D.positive (pair_axis i z)
    have h := (axis_pair D i ho).mpr ⟨rfl,rfl⟩
    exact ⟨ho,hn,h.1,h.2,.inr (chart_axis ha (pair_axis i z) hh).2⟩

theorem inner_points (ha : Signs3 a) (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) (X : Pt) :
    inside L X ∧ labelled (family hL hw) a F ε i X ↔
      X = near i L 1 ∨ X = near i L (-1) := by
  obtain ⟨x,y,z,rfl⟩ := point_surjective i X
  have h : point i x y z = innerPoint i L (x-L) (y-L) (z-L) := by simp [innerPoint]
  rw [h,inside_iff ha hL hw he hF i,two_tips_bubble_iff (by positivity) (by linarith)]
  simp only [near,m,r,innerPoint,point_inj,neg_one_mul,one_mul,add_right_inj]
  tauto

theorem labelled_iff (ha : Signs3 a) (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) (X : Pt) :
    labelled (family hL hw) a F ε i X ↔
      X = far i L a 1 ∨ X = near i L 1 ∨ X = near i L (-1) := by
  rw [← outside_iff (family hL hw) ha he hF,← inner_points ha hL hw he hF]
  tauto

/-! ## Side tests on segments from the old and new poles -/

theorem sq_sign (hs : Signs s) : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num

theorem sign_mul (hs : Signs s) (ht : Signs t) : Signs (s*t) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num [Signs]

theorem sign_neg (hs : Signs s) : Signs (-s) := by
  rcases hs with rfl|rfl <;> norm_num [Signs]

theorem sgn_sign (hs : Signs s) : sgn s = s := by
  rcases hs with rfl|rfl <;> norm_num [sgn]

theorem sign_ne (hs : Signs s) : s ≠ 0 := by
  rcases hs with rfl|rfl <;> norm_num

theorem level_pos (hL : 0 < L) : 0 < level L := by unfold level; positivity

theorem r_bounds (hL : 0 < L) :
    L/20000 < r L ∧ r L < L/10000 ∧
      (m L)^2 + (m L)^2 + (r L)^2 = (L/10000)^2 := by
  have hd : 0 < L/10000 := by positivity
  have hk : L/10000 < (L/100)/10 := by linarith
  obtain ⟨hl,hu⟩ := pair_coord_bounds hd hk
  have hr : 0 < r L := Real.sqrt_pos.mpr (free_sq_pos hd hk)
  have hes : (r L)^2 = (L/10000)^2 - 2 * (m L)^2 :=
    Real.sq_sqrt (free_sq_pos hd hk).le
  change -(L/10000)/20 < m L at hl
  change m L < 0 at hu
  have hm : (m L)^2 < (L/20000)^2 := sq_lt_sq' (by linarith) (by linarith)
  refine ⟨(sq_lt_sq₀ (by positivity) hr.le).mp ?_,
    (sq_lt_sq₀ hr.le hd.le).mp ?_,by linarith⟩
  · linarith [sq_pos_of_pos hL]
  · linarith [sq_pos_of_neg hu]

theorem r_pos (hL : 0 < L) : 0 < r L := by linarith [(r_bounds hL).1]

theorem distinct (hL : 0 < L) (i : Fin 3) : near i L 1 ≠ near i L (-1) := by
  simp only [Ne,near,innerPoint,point_inj,one_mul,neg_one_mul,add_right_inj]
  rintro ⟨_,_,h⟩
  linarith [r_pos hL]

theorem labelled_three (ha : Signs3 a) (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) :
    {X | labelled (family hL hw) a F ε i X}.ncard = 3 := by
  have ho : ¬ inside L (far i L a 1) := axis_outside hL (pair_axis _ _)
  have hn : ∀ s, Signs s → inside L (near i L s) := by
    intro s hs
    apply ((inner_points ha hL hw he hF i _).mpr ?_).1
    rcases hs with rfl|rfl <;> tauto
  refine Set.ncard_eq_three.mpr ⟨far i L a 1,near i L 1,near i L (-1),
    fun e => ho (e.symm ▸ hn 1 (.inr rfl)),fun e => ho (e.symm ▸ hn (-1) (.inl rfl)),
    distinct hL i,?_⟩
  ext X
  exact labelled_iff ha hL hw he hF i X

/-- A whole coordinate axis meets its own test disk only at zero. -/
theorem test_axis (D : Family L) (i : Fin 3) (z : ℝ) :
    retained D i (point i 0 0 z) ↔ z = 0 := by
  have hx : point i 0 0 z = place i z 0 0 := by fin_cases i <;> rfl
  rw [hx]
  constructor
  · intro h
    rcases near_axis (x:=z) (y:=0) (z:=0) D i h with h'|h'
    · exact h'
    linarith [sq_pos_of_pos D.positive]
  · rintro rfl
    exact axis_fixed D i (.inl rfl)

def ray (i : Fin 3) (L s t : ℝ) := innerPoint i L (t*m L) (t*m L) (t*(s*r L))

/-- The power of the test sphere on the radial segment. -/
def power (L s t : ℝ) := t^2 * (L/10000)^2 + 2*(L/100)*(t*(s*r L))

theorem ray_sq (hL : 0 < L) (hs : Signs s) (t : ℝ) :
    sqLen (t*(s*r L)) (t*m L) (t*m L) = t^2 * (L/10000)^2 := by
  unfold sqLen
  rw [mul_pow,mul_pow,mul_pow,sq_sign hs,← (r_bounds hL).2.2]
  ring

theorem ray_side (hL : 0 < L) (hs : Signs s) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 < s * power L s t := by
  have hh : t * (L/10000)^2 ≤ (L/10000)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) ht.2
  have hr : L/20000 * L < r L * L := mul_lt_mul_of_pos_right (r_bounds hL).1 hL
  have hp : 0 < s * (t * (L/10000)^2) + 2*(L/100)*r L := by
    have hpos := mul_pos ht.1 (sq_pos_of_pos (by positivity : 0 < L/10000))
    rcases hs with rfl|rfl <;> linarith [sq_pos_of_pos hL]
  have h : s * power L s t = t * (s * (t * (L/10000)^2) + 2*(L/100)*r L) := by
    unfold power
    rcases hs with rfl|rfl <;> ring
  rw [h]
  exact mul_pos ht.1 hp

theorem test_ray (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (i : Fin 3) (hs : Signs s) (ht : t ∈ Icc (0:ℝ) 1) :
    retained (family hL hw) i (ray i L s t) ↔ t = 0 := by
  have hb : inside L (ray i L s t) := by
    rw [ray,ball_iff,show sqLen (t*m L) (t*m L) (t*(s*r L)) =
      sqLen (t*(s*r L)) (t*m L) (t*m L) by unfold sqLen; ring,ray_sq hL hs]
    have ht2 : t^2 ≤ 1 := by simpa using (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
    linarith [mul_le_of_le_one_left (sq_nonneg (L/10000)) ht2,sq_nonneg L]
  have hz : -(L/100) ≤ t*(s*r L) := by
    have h0 := mul_nonneg ht.1 (r_pos hL).le
    have h1 := mul_le_of_le_one_left (r_pos hL).le ht.2
    rcases hs with rfl|rfl <;> linarith [(r_bounds hL).2.1]
  have hh := tip_iff (x:=t*(s*r L)) (y:=t*m L) (z:=t*m L) (family hL hw) i
  change _ ↔ inside L (ray i L s t) ∧ retained (family hL hw) i (ray i L s t) at hh
  rw [and_iff_right hb,(localTip_good hL hw i).front hz,tip_power,ray_sq hL hs] at hh
  rw [← hh]
  change power L s t = 0 ↔ t = 0
  constructor
  · intro h
    by_contra hne
    have hp := ray_side hL hs ⟨lt_of_le_of_ne ht.1 (Ne.symm hne),ht.2⟩
    rw [h,mul_zero] at hp
    exact lt_irrefl _ hp
  · rintro rfl
    simp [power]

theorem sgn_from_pos (hs : Signs s) (hp : 0 < s*x) : sgn x = s := by
  rcases hs with rfl|rfl
  · simp [sgn,show x < 0 by linarith]
  · have hx : 0 < x := by linarith
    simp [sgn,hx,hx.not_gt]

/-- The side of a continuous defining function at the far end of an
otherwise disjoint segment is fixed by its derivative at the start. -/
theorem segment_side {f : ℝ → ℝ} {d : ℝ} (hs : Signs s)
    (hf : ContinuousOn f (Icc 0 1)) (hz : ∀ u ∈ Icc (0:ℝ) 1, f u = 0 ↔ u = 0)
    (hd : HasDerivAt f d 0) (hp : 0 < s*d) : sgn (f 1) = s := by
  have h0 : f 0 = 0 := (hz 0 ⟨le_rfl,zero_le_one⟩).mpr rfl
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < s*f u ∧ u ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [((hd.tendsto_slope.const_mul s).eventually
      (lt_mem_nhds hp)).filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with u h h' h''
    have hpos : 0 < u := h'
    change 0 < s * slope f 0 u at h
    rw [slope_def_field,h0,sub_zero,sub_zero,← mul_div_assoc,div_pos_iff_of_pos_right hpos] at h
    exact ⟨h,hpos,h''.le⟩
  obtain ⟨u,hpos,hu'⟩ := hu.exists
  apply sgn_from_pos hs
  by_contra! hn
  have hc : ContinuousOn (fun v => s * f v) (Ioc (0:ℝ) 1) :=
    continuousOn_const.mul (hf.mono Ioc_subset_Icc_self)
  obtain ⟨v,hv,he⟩ := isPreconnected_Ioc.intermediate_value
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) hu' hc
    (show (0:ℝ) ∈ Icc (s*f 1) (s*f u) from ⟨hn,hpos.le⟩)
  have hv0 : f v = 0 := (mul_eq_zero.mp he).resolve_left (sign_ne hs)
  exact hv.1.ne' ((hz v ⟨hv.1.le,hv.2⟩).mp hv0)

theorem axis_consistency (D : Family L) (ha : Signs3 a) (hc : Signs3 e)
    (i : Fin 3) (hs : Signs s) {g : ℝ → ℝ} {d : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hz : ∀ u ∈ Icc (0:ℝ) 1, g u = 0 ↔ retained D i (point i 0 0 (u*(s*a i*level L))))
    (hd : HasDerivAt g d 0) (hp : 0 < (e i*(s*a i))*d) : sgn (g 1) = e i * (s*a i) := by
  refine segment_side (sign_mul (hc i) (sign_mul hs (ha i))) hg ?_ hd hp
  intro u hu
  rw [hz u hu,test_axis,mul_eq_zero,or_iff_left (mul_ne_zero
    (sign_ne (sign_mul hs (ha i))) (level_pos D.positive).ne')]

theorem ray_consistency (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (hc : Signs3 e) (i : Fin 3) (hs : Signs s) {g : ℝ → ℝ} {d : ℝ}
    (hg : ContinuousOn g (Icc 0 1))
    (hz : ∀ u ∈ Icc (0:ℝ) 1, g u = 0 ↔ retained (family hL hw) i (ray i L s u))
    (hd : HasDerivAt g d 0) (hp : 0 < (e i*s)*d) : sgn (g 1) = e i * s :=
  segment_side (sign_mul (hc i) hs) hg
    (fun u hu => (hz u hu).trans (test_ray hL hw i hs hu)) hd hp

/-! ## Ordered plane and sphere equations -/

/-- Coordinates (j,k,i) are positively ordered for each cyclic choice.
The fourth row normal is -σa, omitting the positive normalization √3. -/
def planeRows (a e : Fin 3 → ℝ) (σ : ℝ) (i : Fin 3) : Rows :=
  !![e (j i),0,0; 0,e (k i),0; -σ*a (j i),-σ*a (k i),-σ*a i]

def axisSide (a e : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (s : ℝ) := e i * (s*a i*level L)

def planeTerm (a e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) (s : ℝ) :=
  contrib (planeRows a e σ i).det (axisSide a e L i s)

def cofactor (e : Fin 3 → ℝ) (σ : ℝ) (i : Fin 3) := e (j i)*e (k i)*σ

theorem cycle_product (e : Fin 3 → ℝ) (σ : ℝ) (i : Fin 3) :
    cofactor e σ i * e i = σ * κ e := by
  fin_cases i <;> simp [cofactor,j,k,κ] <;> ring

theorem cofactor_sign (hc : Signs3 e) (hσ : Signs σ) (i : Fin 3) :
    Signs (cofactor e σ i) := sign_mul (sign_mul (hc _) (hc _)) hσ

theorem plane_det (a e : Fin 3 → ℝ) (σ : ℝ) (i : Fin 3) :
    (planeRows a e σ i).det = -(cofactor e σ i * a i) := by
  simp [planeRows,Matrix.det_fin_three,cofactor]
  ring

theorem plane_side (ha : Signs3 a) (hc : Signs3 e) (hL : 0 < L) (i : Fin 3) (hs : Signs s) :
    sgn (axisSide a e L i s) = e i*(s*a i) := by
  rw [axisSide,← mul_assoc,mul_comm _ (level L),sgn_mul_pos (level_pos hL),
    sgn_sign (sign_mul (hc i) (sign_mul hs (ha i)))]

theorem indicator_diff (hs : Signs s) :
    ((if s = 1 then (1:ℝ) else 0) - (if -s = 1 then 1 else 0)) = s := by
  rcases hs with rfl|rfl <;> norm_num

/-- The old point changes sides. This loss depends on neither the axis
index nor the direction of the plane. -/
theorem far_change (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) :
    planeTerm a e L σ i 1 - planeTerm a e L σ i (-1) = -(σ*κ e) := by
  unfold planeTerm contrib
  rw [plane_side ha hc hL i (.inr rfl),plane_side ha hc hL i (.inl rfl),
    one_mul,neg_one_mul,mul_neg,← mul_sub,indicator_diff (sign_mul (hc i) (ha i)),
    plane_det,sgn_sign (sign_neg (sign_mul (cofactor_sign hc hσ i) (ha i)))]
  calc
    _ = -(cofactor e σ i * e i * (a i)^2) := by ring
    _ = _ := by rw [sign_sq ha,cycle_product,mul_one]

/-! ## Geometry in the actual frame and in arbitrary matched frames -/

open scoped Matrix

variable {R : Rows}

/-- Rows are the three approach directions in label order.
Right multiplication carries row coordinates into physical space. -/
def ortho (R : Rows) := R * Rᵀ = 1

def cycleOrder (i : Fin 3) : Fin 3 → Fin 3 := ![j i,k i,i]

def cyclicRows (R : Rows) (i : Fin 3) : Rows := R.submatrix (cycleOrder i) id

theorem cyclic_det (R : Rows) (i : Fin 3) : (cyclicRows R i).det = R.det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  fin_cases i <;> simp [cyclicRows,cycleOrder,j,k] <;> ring

theorem reordered_ortho (hR : ortho R) {p : Fin 3 → Fin 3} (hp : Function.Injective p) :
    ortho (R.submatrix p id) := by
  unfold ortho at *
  ext i b
  have h := congrArg (fun N : Rows => N (p i) (p b)) hR
  simpa [Matrix.mul_apply,Matrix.one_apply,hp.eq_iff] using h

theorem cyclic_ortho (hR : ortho R) (i : Fin 3) : ortho (cyclicRows R i) := by
  apply reordered_ortho hR
  intro u v h
  fin_cases i <;> fin_cases u <;> fin_cases v <;> first | rfl | contradiction

theorem ortho_sign (hR : ortho R) : Signs R.det := by
  have hd := congrArg Matrix.det hR
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,← pow_two] at hd
  exact Or.symm (sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans (one_pow 2).symm))

theorem norm_unchanged (hR : ortho R) (v : Fin 3 → ℝ) :
    (v ᵥ* R) ⬝ᵥ (v ᵥ* R) = v ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hR,Matrix.one_mulVec]

/-- The rows are the signed two tip radii and the signed bubble radius
at the actual point with cyclic relative coordinates (m,m,sr). -/
def sphereRows (R : Rows) (e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) (s : ℝ) : Rows :=
  pairBubbleNormals (L/100) (m L) (m L) (s*r L) (e (j i)) (e (k i)) σ * cyclicRows R i

/-- Signed squared distance from the test tip center minus squared radius
in physical coordinates, with the test sign multiplying the difference. -/
def sphereSide (R : Rows) (e : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (s : ℝ) :=
  let V := ![m L,m L,s*r L + L/100] ᵥ* cyclicRows R i
  e i * (V ⬝ᵥ V - (L/100)^2)

def sphereTerm (R : Rows) (e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) (s : ℝ) :=
  contrib (sphereRows R e L σ i s).det (sphereSide R e L i s)

theorem sphere_det (R : Rows) (e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) (s : ℝ) :
    (sphereRows R e L σ i s).det =
      ((L/100)^2 * r L) * (R.det * cofactor e σ i * s) := by
  rw [sphereRows,Matrix.det_mul,cyclic_det,pair_bubble_det,cofactor]
  ring

theorem sphere_sgn (hR : ortho R) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) (hs : Signs s) :
    sgn (sphereRows R e L σ i s).det = R.det * cofactor e σ i * s := by
  rw [sphere_det,sgn_mul_pos (mul_pos (by positivity) (r_pos hL)),
    sgn_sign (sign_mul (sign_mul (ortho_sign hR) (cofactor_sign hc hσ i)) hs)]

theorem sphere_power (hR : ortho R) (e : Fin 3 → ℝ)
    (hL : 0 < L) (i : Fin 3) (hs : Signs s) :
    sphereSide R e L i s = e i * power L s 1 := by
  dsimp only [sphereSide]
  rw [norm_unchanged (cyclic_ortho hR i)]
  rw [dotProduct,Fin.sum_univ_three]
  change e i * (m L * m L + m L * m L + (s*r L+L/100)*(s*r L+L/100) - (L/100)^2) = _
  rw [power,← (r_bounds hL).2.2]
  congr 1
  rcases hs with rfl|rfl <;> ring

theorem sphere_side (hR : ortho R) (hc : Signs3 e)
    (hL : 0 < L) (i : Fin 3) (hs : Signs s) :
    sgn (sphereSide R e L i s) = e i * s := by
  rw [sphere_power hR e hL i hs]
  apply sgn_from_pos (sign_mul (hc i) hs)
  rw [mul_mul_mul_comm,← pow_two,sign_sq hc,one_mul]
  exact ray_side hL hs ⟨zero_lt_one,le_rfl⟩

theorem two_near (hR : ortho R) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) :
    sphereTerm R e L σ i 1 + sphereTerm R e L σ i (-1) = R.det * (σ*κ e) := by
  unfold sphereTerm contrib
  rw [sphere_sgn hR hc hσ hL i (.inr rfl),sphere_sgn hR hc hσ hL i (.inl rfl),
    sphere_side hR hc hL i (.inr rfl),sphere_side hR hc hL i (.inl rfl),
    mul_one,mul_neg_one,mul_one,mul_neg_one,neg_mul,← sub_eq_add_neg,
    ← mul_sub,indicator_diff (hc i),mul_assoc,cycle_product]

def initial (a e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) := planeTerm a e L σ i (-1)

def terminal (R : Rows) (a e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) :=
  planeTerm a e L σ i 1 + (sphereTerm R e L σ i 1 + sphereTerm R e L σ i (-1))

/-- Pointwise computation of all three changes, independent of the
count for the omitted disk. -/
theorem change_formula (hR : ortho R) (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) :
    terminal R a e L σ i - initial a e L σ i = (R.det - 1) * (σ*κ e) := by
  rw [terminal,initial,two_near hR hc hσ hL]
  linarith only [far_change ha hc hσ hL i]

theorem nonzero_product (hc : Signs3 e) (hσ : Signs σ) : σ*κ e ≠ 0 :=
  sign_ne (sign_mul hσ (sign_mul (sign_mul (hc 0) (hc 1)) (hc 2)))

theorem agreement_iff (hR : ortho R) (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) :
    terminal R a e L σ i = initial a e L σ i ↔ R.det = 1 := by
  rw [← sub_eq_zero,change_formula hR ha hc hσ hL,mul_eq_zero,
    or_iff_left (nonzero_product hc hσ),sub_eq_zero]

/-- The original matching in the chart. Both signs of traversal are
included. In reversed traversal the oriented fourth normal is -στa
and σ is measured on that traversal's destination side. -/
def directed (a : Fin 3 → ℝ) (τ : ℝ) : Fin 3 → ℝ := fun i => τ * a i

theorem directed_signs (ha : Signs3 a) (ht : Signs τ) : Signs3 (directed a τ) :=
  fun i => sign_mul ht (ha i)

theorem both_directions (ha : Signs3 a) (ht : Signs τ) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (i : Fin 3) :
    let b := directed a τ
    let G := MarkedFrame.frame b L 1
    (∀ X, labelled (family hL hw) b G ε i X ↔
      X = far i L b 1 ∨ X = near i L 1 ∨ X = near i L (-1)) ∧
    {X | labelled (family hL hw) b G ε i X}.ncard = 3 ∧
    terminal 1 b e L σ i = initial b e L σ i := by
  have hb := directed_signs ha ht
  have hG := MarkedFrame.frame_normal hb L 1
  exact ⟨labelled_iff hb hL hw he hG i,labelled_three hb hL hw he hG i,
    (agreement_iff (R:=1) (by simp [ortho]) hb hc hσ hL i).mpr (Matrix.det_one)⟩

/-! ## Sign-preserving assignments of the ordinary tips -/

abbrev Perm3 := Equiv.Perm (Fin 3)

def assign (R : Rows) (p : Perm3) : Rows := R.submatrix p id

def readSigns (f : Fin 3 → ℝ) (p : Perm3) : Fin 3 → ℝ := fun i => f (p i)

theorem matched_change {f : Fin 3 → ℝ} (hR : ortho R) (p : Perm3)
    (hm : ∀ i, f (p i) = e i) (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (i : Fin 3) :
    terminal (assign R p) a (readSigns f p) L σ i - initial a e L σ i =
      ((assign R p).det - 1) * (σ*κ e) := by
  rw [show readSigns f p = e from funext hm]
  exact change_formula (reordered_ortho hR p.injective) ha hc hσ hL i

theorem proper_matches {f : Fin 3 → ℝ} (hR : ortho R) (p : Perm3)
    (hm : ∀ i, f (p i) = e i) (hp : (assign R p).det = 1)
    (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ) (hL : 0 < L) (i : Fin 3) :
    terminal (assign R p) a (readSigns f p) L σ i = initial a e L σ i := by
  rw [← sub_eq_zero,matched_change hR p hm ha hc hσ hL,hp,sub_self,zero_mul]

theorem improper_change {f : Fin 3 → ℝ} (hR : ortho R) (p : Perm3)
    (hm : ∀ i, f (p i) = e i) (hp : (assign R p).det = -1)
    (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ) (hL : 0 < L) (i : Fin 3) :
    terminal (assign R p) a (readSigns f p) L σ i - initial a e L σ i = -2*σ*κ e ∧
    terminal (assign R p) a (readSigns f p) L σ i ≠ initial a e L σ i := by
  rw [← sub_ne_zero,matched_change hR p hm ha hc hσ hL,hp]
  exact ⟨by ring,mul_ne_zero (by norm_num) (nonzero_product hc hσ)⟩

theorem repeated (hc : Signs3 e) : ∃ i b, i ≠ b ∧ e i = e b := by
  by_cases h : e 0 = e 1
  · exact ⟨0,1,by decide,h⟩
  by_cases h' : e 0 = e 2
  · exact ⟨0,2,by decide,h'⟩
  refine ⟨1,2,by decide,?_⟩
  rcases hc 0 with h0|h0 <;> rcases hc 1 with h1|h1 <;> rcases hc 2 with h2|h2 <;>
    first | exact h1.trans h2.symm | exact (h (h0.trans h1.symm)).elim | exact (h' (h0.trans h2.symm)).elim

/-- Swapping two equal signs reverses the determinant while preserving
the assignment of signs. This concerns frame matching only. -/
theorem both_parities {f : Fin 3 → ℝ} (hc : Signs3 e) (R : Rows)
    (p : Perm3) (hm : ∀ i, f (p i) = e i) :
    ∃ q : Perm3, (∀ i, f (q i) = e i) ∧ (assign R q).det = -(assign R p).det := by
  obtain ⟨u,v,huv,heq⟩ := repeated hc
  refine ⟨(Equiv.swap u v).trans p,?_,?_⟩
  · intro i
    change f (p (Equiv.swap u v i)) = e i
    rw [hm]
    by_cases hi : i = u
    · rw [hi,Equiv.swap_apply_left,heq]
    by_cases hi' : i = v
    · rw [hi',Equiv.swap_apply_right,heq]
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  · change ((assign R p).submatrix (Equiv.swap u v) id).det = _
    rw [Matrix.det_permute,Equiv.Perm.sign_swap huv]
    simp

theorem proper_exists {f : Fin 3 → ℝ} (hc : Signs3 e) (hR : ortho R)
    (p : Perm3) (hm : ∀ i, f (p i) = e i) :
    ∃ q : Perm3, (∀ i, f (q i) = e i) ∧ (assign R q).det = 1 := by
  have hR' : ortho (assign R p) := reordered_ortho hR p.injective
  rcases ortho_sign hR' with h|h
  · obtain ⟨q,hq,hq'⟩ := both_parities hc R p hm
    exact ⟨q,hq,by rw [hq',h,neg_neg]⟩
  exact ⟨p,hm,h⟩

def negatives (e : Fin 3 → ℝ) := Fintype.card {i // e i = -1}

/-- The number of negative ordinary tips suffices for a proper matching
of frames when the labels are free. No motion relative to fixed circles
is asserted here. -/
theorem same_number {f : Fin 3 → ℝ} (hc : Signs3 e) (hf : Signs3 f) (hR : ortho R)
    (hn : negatives e = negatives f) :
    ∃ p : Perm3, (∀ i, f (p i) = e i) ∧ (assign R p).det = 1 := by
  unfold negatives at hn
  obtain ⟨g⟩ := Fintype.card_eq.mp hn
  apply proper_exists hc hR g.extendSubtype
  intro i
  by_cases h : e i = -1
  · exact (g.extendSubtype_mem i h).trans h.symm
  have h' : f (g.extendSubtype i) ≠ -1 := g.extendSubtype_not_mem i h
  exact ((hf _).resolve_left h').trans ((hc i).resolve_left h).symm

/-- If the physical fourth coorientation is held fixed when time is
reversed, the sign on the insertion side must reverse too. In the
directed convention the plane normal and the ambient times agree. -/
theorem reversal (a e : Fin 3 → ℝ) (σ : ℝ) (ht : Signs τ)
    (i : Fin 3) (X : Pt) (s : ℝ) :
    planeRows (directed a τ) e (τ*σ) i = planeRows a e σ i ∧
    (height (directed a τ) X = s * level L ↔ height a X = s * τ * level L) := by
  constructor
  · rcases ht with rfl|rfl <;> simp [planeRows,directed]
  · unfold height directed
    rcases ht with rfl|rfl <;> constructor <;> intro h <;> linarith

/-! ## A sum evaluated at the chart points themselves -/

def coord : Fin 3 → Pt → ℝ := ![Prod.fst,fun X => X.2.1,fun X => X.2.2]

theorem coords (i : Fin 3) (x y z : ℝ) :
    coord (j i) (point i x y z) = x ∧ coord (k i) (point i x y z) = y ∧
      coord i (point i x y z) = z := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

open Classical in
def evaluate (a e : Fin 3 → ℝ) (L σ : ℝ) (i : Fin 3) (X : Pt) :=
  if inside L X then
    contrib (pairBubbleNormals (L/100)
      (coord (j i) X - L) (coord (k i) X - L) (coord i X - L)
      (e (j i)) (e (k i)) σ).det
      (e i * (normSq (X - pole L) + 2*(L/100)*(coord i X - L)))
  else contrib (planeRows a e σ i).det (e i * coord i X)

theorem evaluate_far (a e : Fin 3 → ℝ) (hL : 0 < L) (σ : ℝ) (i : Fin 3) :
    evaluate a e L σ i (far i L a 1) = planeTerm a e L σ i 1 := by
  rw [evaluate,far,if_neg (axis_outside hL (pair_axis i _)),(coords i _ _ _).2.2]
  rfl

theorem near_in (hL : 0 < L) (i : Fin 3) (hs : Signs s) :
    inside L (near i L s) ∧ normSq (near i L s - pole L) = (L/10000)^2 := by
  have hh : normSq (near i L s - pole L) = (L/10000)^2 := by
    rw [← (r_bounds hL).2.2]
    fin_cases i <;> simp [near,innerPoint,normSq,pole,point,cyclic,place,mul_pow,sq_sign hs,
      add_assoc,add_comm]
  exact ⟨by rw [inside,hh]; linarith [sq_nonneg L],hh⟩

theorem evaluate_near (a e : Fin 3 → ℝ) (hL : 0 < L) (σ : ℝ) (i : Fin 3)
    (hs : Signs s) :
    evaluate a e L σ i (near i L s) = sphereTerm 1 e L σ i s := by
  obtain ⟨h,h'⟩ := near_in hL i hs
  obtain ⟨hj,hk,hi⟩ := coords i (L+m L) (L+m L) (L+s*r L)
  rw [evaluate,if_pos h,h',near,innerPoint,hj,hk,hi,add_sub_cancel_left,
    add_sub_cancel_left,sphereTerm,sphere_power (by simp [ortho]) e hL i hs,
    sphereRows,Matrix.det_mul,cyclic_det,Matrix.det_one,mul_one]
  simp [power]

/-- An explicit finite sum on precisely the labelled triple points of
the constructed endpoint. Each summand uses physical chart coordinates.
The incoming side and normal use the same directed fourth coorientation. -/
theorem actual_weights (ha : Signs3 a) (hc : Signs3 e) (hσ : Signs σ)
    (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3) :
    ∃ S : Finset Pt, (∀ X, X ∈ S ↔ labelled (family hL hw) a F ε i X) ∧
      (∑ X ∈ S, evaluate a e L σ i X) =
        contrib (planeRows a e σ i).det (e i * coord i (far i L a (-1))) := by
  classical
  have ho : ¬ inside L (far i L a 1) := axis_outside hL (pair_axis _ _)
  have h₁ : far i L a 1 ≠ near i L 1 :=
    fun h => ho (h.symm ▸ (near_in hL i (.inr rfl)).1)
  have h₂ : far i L a 1 ≠ near i L (-1) :=
    fun h => ho (h.symm ▸ (near_in hL i (.inl rfl)).1)
  refine ⟨{far i L a 1,near i L 1,near i L (-1)},?_,?_⟩
  · intro X
    rw [labelled_iff ha hL hw he hF i X]
    simp
  · rw [Finset.sum_insert (by simp [h₁,h₂]),Finset.sum_insert (by simp [distinct hL i]),
      Finset.sum_singleton,evaluate_far a e hL,evaluate_near a e hL σ i (.inr rfl),
      evaluate_near a e hL σ i (.inl rfl)]
    have h := (agreement_iff (R:=1) (by simp [ortho]) ha hc hσ hL i).mpr Matrix.det_one
    rw [far,(coords i _ _ _).2.2]
    exact h

/-! ## Why the radial coorientations extend from the poles

A continuous nonzero multiple of the radius on each indicated open
hemisphere has the sign of its value at the pole. For the bubble we use
the hemisphere where the j coordinate is negative. It contains both
triples, even the one with positive i coordinate, and avoids the port.
-/

abbrev V := MarkedBendBridge.E

def hemi (d c : ℝ) : Set V := {X | ‖X‖ = d ∧ 0 < c * X 0}

theorem hemi_connected {d : ℝ} (hd : 0 < d) (c : ℝ) : IsPreconnected (hemi d c) := by
  let S : Set V := {X | 0 < c * X 0}
  let φ : V → V := fun X => (d / ‖X‖) • X
  have hs : Convex ℝ S := by
    refine convex_halfSpace_gt (f:=fun X : V => c * X 0) ⟨?_,?_⟩ 0
    · intro X Y
      simp [mul_add]
    · intro b X
      simp [mul_left_comm]
  have hn (X : V) (h : X ∈ S) : 0 < ‖X‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    simp [S] at h
  have hc : ContinuousOn φ S :=
    (continuousOn_const.div continuous_id.norm.continuousOn (fun X h => (hn X h).ne')).smul
      continuousOn_id
  have he : φ '' S = hemi d c := by
    ext X
    constructor
    · rintro ⟨Y,hY,rfl⟩
      have hp := div_pos hd (hn Y hY)
      refine ⟨?_,?_⟩
      · rw [show φ Y = (d/‖Y‖) • Y from rfl,norm_smul_of_nonneg hp.le,div_mul_cancel₀ _ (hn Y hY).ne']
      · change 0 < c * ((d/‖Y‖) * Y 0)
        rw [mul_left_comm]
        exact mul_pos hp hY
    · rintro ⟨h,h'⟩
      exact ⟨X,h',by simp [φ,h,hd.ne']⟩
  rw [← he]
  exact hs.isPreconnected.image φ hc

theorem hemi_norm {d c : ℝ} {X : V} (hx : X ∈ hemi d c) :
    sqLen (X 0) (X 1) (X 2) = d^2 := by
  have h : vector (X 0) (X 1) (X 2) = X := by
    ext i
    fin_cases i <;> rfl
  rw [← vector_sq,h,hx.1]

theorem hemi_of_sq {d c : ℝ} (hd : 0 < d)
    (h : sqLen x y z = d^2) (hp : 0 < c*x) : vector x y z ∈ hemi d c := by
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) hd.le).mp ?_,hp⟩
  rw [vector_sq,h]

theorem tip_hemi (hL : 0 < L) (hw : ∀ i, w i ∈ Ioc 0 (L/10000))
    (i : Fin 3) {X : V} (h : X ∈ hemi (L/100) 1) :
    localTip (family hL hw) i (X 0-L/100) (X 1) (X 2) := by
  rw [(localTip_good hL hw i).front (by linarith [h.2]),Tip,sub_add_cancel]
  exact hemi_norm h

theorem bubble_hemi (ha : Signs3 a) (hL : 0 < L)
    (he : ε ∈ Ioc 0 (L/1000000)) (hF : Normal a L F) (i : Fin 3)
    {X : V} (h : X ∈ hemi (L/10000) (-1)) :
    rotatedBubble a F L ε i (X 0) (X 1) (X 2) :=
  (rotated_good ha hL he hF i (.inl (by linarith [h.2]))).mpr (hemi_norm h)

def tipPole (L : ℝ) := vector (L/100) 0 0

def bubblePole (L : ℝ) := vector (crossing L - L) (crossing L - L) (crossing L - L)

def tipJ (L s : ℝ) := vector (m L + L/100) (m L) (s*r L)

def tipK (L s : ℝ) := vector (m L + L/100) (s*r L) (m L)

def bubbleRadius (L s : ℝ) := vector (m L) (m L) (s*r L)

theorem anchor_points (hL : 0 < L) (hs : Signs s) :
    tipPole L ∈ hemi (L/100) 1 ∧ tipJ L s ∈ hemi (L/100) 1 ∧
    tipK L s ∈ hemi (L/100) 1 ∧ bubblePole L ∈ hemi (L/10000) (-1) ∧
    bubbleRadius L s ∈ hemi (L/10000) (-1) := by
  have hd : 0 < L/10000 := by positivity
  have hk : L/10000 < (L/100)/10 := by linarith
  have hρ : 0 < L/100 := by positivity
  have h : TwoTipsBubble (L/100) (L/10000) (m L) (m L) (s*r L) := by
    rw [two_tips_bubble_iff hd hk]
    exact ⟨rfl,rfl,by rcases hs with rfl|rfl <;> simp [r]⟩
  have hm : -(L/10000)/20 < m L ∧ m L < 0 := pair_coord_bounds hd hk
  have hp : 0 < 1*(m L + L/100) := by linarith [hm.1]
  have hu := (crossing_bounds hL).2
  exact ⟨hemi_of_sq hρ (by simp [sqLen]) (by positivity),
    hemi_of_sq hρ h.1 hp,hemi_of_sq hρ h.2.1 hp,
    hemi_of_sq hd ((crossing_iff hL hu.le).mpr rfl) (by linarith),
    hemi_of_sq hd h.2.2 (by linarith [hm.2])⟩

def anchored (d c : ℝ) (f : V → ℝ) (P : V) (b : ℝ) :=
  ContinuousOn f (hemi d c) ∧ (∀ X ∈ hemi d c, f X ≠ 0) ∧ sgn (f P) = b

theorem anchor_sgn {d c b : ℝ} {f : V → ℝ} {X P : V} (hd : 0 < d)
    (h : anchored d c f P b) (hp : P ∈ hemi d c) (hx : X ∈ hemi d c) :
    sgn (f X) = b := by
  have hconn := hemi_connected hd c
  rw [← h.2.2]
  rcases (h.2.1 X hx).lt_or_gt with hX|hX <;>
    rcases (h.2.1 P hp).lt_or_gt with hP|hP
  · simp [sgn,hX,hP]
  · obtain ⟨Y,hY,hy⟩ := hconn.intermediate_value hx hp h.1 (show (0:ℝ) ∈ Icc (f X) (f P)
      from ⟨hX.le,hP.le⟩)
    exact (h.2.1 Y hY hy).elim
  · obtain ⟨Y,hY,hy⟩ := hconn.intermediate_value hp hx h.1 (show (0:ℝ) ∈ Icc (f P) (f X)
      from ⟨hP.le,hX.le⟩)
    exact (h.2.1 Y hY hy).elim
  · simp [sgn,hX,hP,hX.not_gt,hP.not_gt]

theorem product_sgn (u v : ℝ) : sgn (u*v) = sgn u * sgn v := by
  rcases lt_trichotomy u 0 with h|h|h
  · have hh := sgn_mul_pos (neg_pos.mpr h) v
    rw [neg_mul,sgn_neg] at hh
    rw [show sgn u = -1 by simp [sgn,h],neg_one_mul,← hh,neg_neg]
  · simp [h,sgn]
  · rw [sgn_mul_pos h,show sgn u = 1 by simp [sgn,h,h.not_gt],one_mul]

/-- The signed determinant is unchanged for any continuous nonzero
radial factors with the indicated signs at the actual poles.
The J and K inputs use each tip's own cyclic coordinate system. -/
theorem radial_det {f g b : V → ℝ} (hL : 0 < L) (i : Fin 3) (hs : Signs s)
    (hf : anchored (L/100) 1 f (tipPole L) (e (j i)))
    (hg : anchored (L/100) 1 g (tipPole L) (e (k i)))
    (hb : anchored (L/10000) (-1) b (bubblePole L) σ) :
    sgn (pairBubbleNormals (L/100) (m L) (m L) (s*r L)
      (f (tipJ L s)) (g (tipK L s)) (b (bubbleRadius L s))).det = cofactor e σ i * s := by
  obtain ⟨hp,hj,hk,h₄,hb'⟩ := anchor_points hL hs
  rw [pair_bubble_det,mul_comm _ ((L/100)^2),mul_assoc,sgn_mul_pos (by positivity),
    product_sgn,product_sgn,product_sgn,anchor_sgn (by positivity) hf hp hj,
    anchor_sgn (by positivity) hg hp hk,anchor_sgn (by positivity) hb h₄ hb',
    mul_comm s,sgn_mul_pos (r_pos hL),sgn_sign hs]
  rfl

/-! ## Flat germs at the far point -/

theorem ordinary_germ (D : Family L) (i : Fin 3) (h : y = 0 ∨ z = 0) :
    ∃ p, D.patch L 1 i p = cyclic i 0 y z ∧ normal (D.patch L 1) i p = place i 1 0 0 := by
  have hL := D.positive
  have flat (u v : ℝ) (huv : u = 0 ∨ v = 0) :
      ∃ p, D.patch L 1 i p = place i 0 u v ∧ normal (D.patch L 1) i p = place i 1 0 0 := by
    let p : Plane := WithLp.toLp 2 ![u,v]
    have hs : 2 * (L/10) < ‖p - center L‖ := by
      apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [plane_norm]
      change _ < (u-L)^2 + (v-L)^2
      rcases huv with rfl|rfl
      · linarith [sq_pos_of_pos hL,sq_nonneg (v-L)]
      · linarith [sq_pos_of_pos hL,sq_nonneg (u-L)]
    have hn : ContinuousAt (fun q : Plane => ‖q - center L‖) p :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have hg : D.patch L 1 i =ᶠ[𝓝 p] original i := by
      filter_upwards [hn.eventually (lt_mem_nhds hs)] with q hq
      exact D.fixed (finalActive hL) i hq.le
    refine ⟨p,hg.self_of_nhds,?_⟩
    rw [normal,hg.fderiv_eq,initial_derivative,initial_derivative,oriented_plane]
  unfold cyclic
  split
  · exact flat z y h.symm
  exact flat y z h

theorem far_germs (D : Family L) (ha : Signs3 a) (i : Fin 3) :
    let X := far i L a 1
    (∃ p, D.patch L 1 (j i) p = X ∧ normal (D.patch L 1) (j i) p = place (j i) 1 0 0) ∧
    (∃ q, D.patch L 1 (k i) q = X ∧ normal (D.patch L 1) (k i) q = place (k i) 1 0 0) ∧
    height a X = level L ∧ L^2 < normSq (X - foot a L) := by
  let z := 1 * a i * level L
  have hj : cyclic (j i) 0 0 z = far i L a 1 := by fin_cases i <;> rfl
  have hk : cyclic (k i) 0 z 0 = far i L a 1 := by fin_cases i <;> rfl
  have hh : height a (far i L a 1) = level L := by
    rw [far,height_axis,one_mul,← mul_assoc,← pow_two,sign_sq ha,one_mul]
  dsimp only
  refine ⟨hj ▸ ordinary_germ (y:=0) (z:=z) D (j i) (.inl rfl),
    hk ▸ ordinary_germ (y:=z) (z:=0) D (k i) (.inr rfl),hh,?_⟩
  rw [annulus_sq ha hh,axis_norm (X:=far i L a 1) ha (pair_axis i z) hh]
  linarith [sq_pos_of_pos D.positive]

end MarkedAdditional
end

#print axioms MarkedAdditional.plane_iff
#print axioms MarkedAdditional.labelled_iff
#print axioms MarkedAdditional.labelled_three
#print axioms MarkedAdditional.axis_consistency
#print axioms MarkedAdditional.ray_consistency
#print axioms MarkedAdditional.far_change
#print axioms MarkedAdditional.two_near
#print axioms MarkedAdditional.agreement_iff
#print axioms MarkedAdditional.both_directions
#print axioms MarkedAdditional.proper_matches
#print axioms MarkedAdditional.improper_change
#print axioms MarkedAdditional.same_number
#print axioms MarkedAdditional.reversal
#print axioms MarkedAdditional.actual_weights
#print axioms MarkedAdditional.tip_hemi
#print axioms MarkedAdditional.bubble_hemi
#print axioms MarkedAdditional.radial_det
#print axioms MarkedAdditional.far_germs
