import SwitchShear

/-!
# Enclosures for the stems

The wide bound L/5 includes the flat return annuli. An inner segment
is rigid. Everywhere else either the original q-coordinate survives
or the returned tube has q at least 2L.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open MarkedRound (step step_smooth step_range)

variable {L k s u q v : ℝ} {Z : Pt}

/-- A far point is separated from the switching ball in its own
horizontal ray coordinate and has room in the wall chart. -/
structure Far (L : ℝ) (Z : Pt) : Prop where
  x : |Z.1| ≤ 8*L
  lower : 2*L ≤ Z.2.1
  upper : Z.2.1 ≤ 8*L

theorem push_bound (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hq : q ∈ Icc (4*L) (5*L)) : |push L k s q| ≤ 11*L-q := by
  have h := (slide_bound hs q).trans (show L ≤ 11*L-q by linarith [hq.2])
  apply abs_le.mpr
  apply mix_bounds (step_range _ _ _) (abs_le.mp h)
  apply abs_le.mp
  rw [hk.abs, abs_of_nonneg (by linarith [hq.2] : 0 ≤ 11*L-q)]

theorem bend_bound (hL : 0 < L) (hk : Sign k) (hq : q ∈ Icc (4*L) (5*L))
    {g : ℝ} (hg : |g| ≤ L/5 + (11*L-q)) :
    q + bend L k g ∈ Icc (2*L) (8*L) := by
  rcases le_total (k*g) (2*L) with h|h
  · rw [bend,step_zero (by linarith) h,zero_mul,add_zero]
    constructor <;> linarith [hq.1,hq.2]
  have he : q + bend L k g = mix (step (2*L) (3*L) (k*g)) q (q + k*g - 4*L) := by
    unfold mix bend
    ring
  rw [he]
  apply mix_bounds (step_range _ _ _)
  · constructor <;> linarith [hq.1,hq.2]
  constructor <;> linarith [hq.1,(abs_le.mp ((hk.abs g).trans_le hg)).2]

theorem drop_bound (hL : 0 < L) (hk : Sign k) (hq : q ≤ 5*L)
    {g : ℝ} (hg : |g| ≤ 8*L) : |g - drop L k (q + bend L k g)| ≤ 8*L := by
  rcases le_or_gt (q + bend L k g) (5*L) with h|h
  · simpa [drop,step_zero (by linarith : 5*L < 6*L) h] using hg
  have hkg : 4*L < k*g := by
    by_contra! h'
    have hn : bend L k g ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (step_range _ _ _).1 (sub_nonpos.mpr h')
    linarith
  have hb : bend L k g = k*g-4*L := by
    rw [bend,step_one (by linarith) (by linarith),one_mul]
  rw [← hk.abs, mul_sub, drop, mul_left_comm k, hk.mul, hb]
  have ht := step_range (5*L) (6*L) (q + (k*g-4*L))
  rw [hb] at h
  have h0 : 0 ≤ q + (k*g-4*L) - 3*L := by linarith
  apply abs_le.mpr
  constructor
  · linarith [mul_le_of_le_one_left h0 ht.2]
  · linarith [mul_nonneg ht.1 h0,(abs_le.mp ((hk.abs g).trans_le hg)).2]

theorem shear_middle (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L/5) (hq : q ∈ Icc (4*L) (5*L)) (v : ℝ) :
    Far L (shear L k s (u,q,v)) := by
  let g := u + push L k s q
  have hg : |g| ≤ L/5 + (11*L-q) :=
    (abs_add_le _ _).trans (add_le_add hu (push_bound hL hk hs hq))
  have hh := bend_bound hL hk hq hg
  exact ⟨drop_bound hL hk hq.2 (g:=g) (by linarith [hq.1]), hh.1, hh.2⟩

theorem shear_far (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L/5) (hq : q ∈ Icc (2*L) (7*L)) (v : ℝ) :
    Far L (shear L k s (u,q,v)) := by
  rcases le_total q (4*L) with h|h
  · rw [shear_first hL hk hs (by linarith) h, slide_last hL hq.1]
    refine ⟨?_,hq.1,h.trans (by linarith)⟩
    change |u + L| ≤ _
    linarith [abs_add_le u L, abs_of_pos hL]
  rcases le_total q (5*L) with h'|h'
  · exact shear_middle hL hk hs hu ⟨h,h'⟩ _
  rw [shear_last hL hk hu ⟨h',hq.2⟩]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((hk.abs u).trans_le hu)
  constructor
  · change |k*(7*L-q)| ≤ _
    rw [hk.abs, abs_of_nonneg (sub_nonneg.mpr hq.2)]
    linarith
  · change _ ≤ 7*L + k*u; linarith
  · change 7*L + k*u ≤ _; linarith

/-- Input to the shear is a supported rotation of a straight stem. -/
def route (L k s z : ℝ) (Z : Pt) : Pt := shear L k s (twist L z Z)

theorem route_chart (L k s z : ℝ) : Chart (route L k s z) :=
  (shear_chart L k s).comp (twist_chart L z)

theorem route_smooth (L k : ℝ) : ContDiff ℝ ∞
    (fun p : ℝ × ℝ × Pt => route L k p.1 p.2.1 p.2.2) :=
  (shear_smooth L k).comp (contDiff_fst.prodMk ((twist_smooth L).comp contDiff_snd))

@[simp] theorem route_third (L k s z : ℝ) (Z : Pt) :
    (route L k s z Z).2.2 = Z.2.2 := rfl

theorem route_front (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hr : radialSq Z ≤ (L/2)^2) (z : ℝ) :
    route L k s z Z = ((spin z Z).1 + s, (spin z Z).2.1, Z.2.2) := by
  rw [route,twist_inside hL hr]
  have h : (spin z Z).1^2 + (spin z Z).2.1^2 ≤ L^2 := by
    change radialSq _ ≤ _
    rw [spin_sq]
    nlinarith
  have h₁ : |(spin z Z).1| ≤ L :=
    abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) hL.le
  have h₂ : (spin z Z).2.1 ≤ L :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) hL.le
  exact shear_front hL hk hs h₁ h₂ _

theorem route_last (hL : 0 < L) (hk : Sign k) (hu : |u| ≤ L/5)
    (hq : q ∈ Icc (5*L) (7*L)) (s z v : ℝ) :
    route L k s z (u,q,v) = (k*(7*L-q),7*L + k*u,v) := by
  have hr : L^2 ≤ radialSq (u,q,v) := by
    simp only [radialSq]
    nlinarith [hq.1,sq_nonneg u]
  rw [route,twist_outside hL hr,shear_last hL hk hu hq]

theorem route_far (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L/5) (hq : q ∈ Icc (2*L) (7*L)) (z v : ℝ) :
    Far L (route L k s z (u,q,v)) := by
  have hr : L^2 ≤ radialSq (u,q,v) := by
    simp only [radialSq]
    nlinarith [hq.1,sq_nonneg u]
  rw [route,twist_outside hL hr]
  exact shear_far hL hk hs hu hq _

theorem route_near (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L/5) (hq : q ≤ 2*L) (z v : ℝ) :
    let R := twist L z (u,q,v)
    route L k s z (u,q,v) = (R.1 + slide L s R.2.1, R.2.1, v) := by
  obtain ⟨h1,h2⟩ := twist_bound (Z:=(u,q,v)) hL (by dsimp; linarith) z
  have hb : (twist L z (u,q,v)).2.1 ≤ 4*L := by
    rcases h2 with h|h
    · rw [h]; dsimp; linarith
    · linarith [(abs_le.mp h).2]
  exact shear_first hL hk hs h1 hb _

theorem route_bound (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (hu : |u| ≤ L/5) (hq : q ∈ Icc (-L) (7*L)) (z v : ℝ) :
    |(route L k s z (u,q,v)).1| ≤ 8*L ∧ |(route L k s z (u,q,v)).2.1| ≤ 8*L := by
  rcases le_total q (2*L) with h|h
  · rw [route_near hL hk hs hu h]
    obtain ⟨h1,h2⟩ := twist_bound (Z:=(u,q,v)) hL (by dsimp; linarith) z
    dsimp only
    constructor
    · exact (abs_add_le _ _).trans ((add_le_add h1 (slide_bound hs _)).trans (by linarith))
    · rcases h2 with hh|hh
      · rw [hh]
        apply abs_le.mpr
        constructor <;> dsimp <;> linarith [hq.1]
      · linarith
  have hf := route_far hL hk hs hu ⟨h,hq.2⟩ z v
  exact ⟨hf.x,abs_le.mpr ⟨by linarith [hf.lower],hf.upper⟩⟩

end WallSwitch
end
