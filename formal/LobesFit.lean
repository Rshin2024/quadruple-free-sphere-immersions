import LobesOriented

/-!
# Arbitrary overlap and arbitrarily small roundings

For every prescribed pair of centres, the two turns can be confined
to any prescribed neighborhoods of the two inner poles. The intervening
horizontal stem lies inside both open disks.
-/

noncomputable section
namespace SphereQ.Lobes.Round
open Set Filter Topology
open scoped ContDiff

structure Small (R : Round) (ε : ℝ) : Prop where
  stem_small : R.b < ε
  right : ∀ s ∈ Icc (R.m-R.d) (R.m+R.d),
    (R.X s - (R.c-1))^2 + R.height s^2 < ε^2
  left : ∀ s ∈ Icc (-(R.m+R.d)) (-(R.m-R.d)),
    (R.X s - (1-R.c))^2 + R.height s^2 < ε^2

variable (R : Round) {s c ε : ℝ}

theorem inside_both (hs : |s| ≤ R.m-R.d) :
    (R.X s-R.c)^2+R.height s^2 < 1 ∧ (R.X s+R.c)^2+R.height s^2 < 1 := by
  have hn : R.X |s| ≤ 0 := by
    rcases (abs_nonneg s).eq_or_lt with h|h
    · rw [← h,R.X_midpoint]
    exact (R.X_neg h (by linarith [R.width])).le
  have hx : |R.X s| ≤ 2*R.k*R.m^3 := by
    rw [← R.X_abs,abs_of_nonpos hn]
    linarith [R.X_lower (abs_nonneg s)]
  have hm : |R.X s-R.c| ≤ R.c+2*R.k*R.m^3 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [R.center]
  have hp : |R.X s+R.c| ≤ R.c+2*R.k*R.m^3 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [R.center]
  rw [R.height_flat hs]
  have h1 := sq_le_sq.mpr (hm.trans (le_abs_self _))
  have h2 := sq_le_sq.mpr (hp.trans (le_abs_self _))
  constructor <;> linarith [R.low]

theorem turn_estimate (hs : s ∈ Icc (R.m-R.d) (R.m+R.d))
    (hx : R.X s < R.c-1+ε^2/2) :
    (R.X s - (R.c-1))^2 + R.height s^2 < ε^2 := by
  have hp : 0 < s := by linarith [R.turning,R.narrow,hs.1]
  have hi : s ∈ Icc (0:ℝ) 1 := ⟨hp.le,hs.2.trans R.end_band.le⟩
  have hh := pow_le_pow_left₀ (R.height_nonneg s) (R.height_le hi (R.X_neg hp hs.2).le) 2
  rw [R.ideal_sq hi,circularSq] at hh
  linarith

theorem small_of_window (hb : R.b < ε)
    (hh : ∀ s ∈ Icc (R.m-R.d) (R.m+R.d), R.X s < R.c-1+ε^2/2) : Small R ε := by
  have h (s) (hs : s ∈ Icc (R.m-R.d) (R.m+R.d)) := R.turn_estimate hs (hh s hs)
  refine ⟨hb,h,fun s hs => ?_⟩
  have he := h (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [R.X_odd,R.height_even] at he
  linarith

theorem fit (hc : 0 < c) (hu : c < 1) (hε : 0 < ε) :
    ∃ R : Round, R.c = c ∧ Small R ε := by
  let δ := min (1-c) (ε^2/2) / 2
  have hd : 0 < δ := by unfold δ; have := sub_pos.mpr hu; positivity
  have hm : δ < min (1-c) (ε^2/2) := half_lt_self (lt_min (by linarith) (by positivity))
  obtain ⟨m,k,h₁,h₂,h₃,h₄,h₅⟩ := choose_turn hc hd (lt_min_iff.mp hm).1
  have hl : c + 2*k*m^3 < 1 := by linarith
  have hq : 0 < 1 - (c+2*k*m^3)^2 := by
    have hp : 0 < c+2*k*m^3 := by positivity
    nlinarith
  let b := min ε (Real.sqrt (1 - (c+2*k*m^3)^2)) / 2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < min ε (Real.sqrt (1 - (c+2*k*m^3)^2)) := half_lt_self (by positivity)
  have hbq := (Real.lt_sqrt hb.le).mp (lt_min_iff.mp hb').2
  let curve := fun s => k * axial (3*m^2) s
  have hcur : Continuous curve := continuous_const.mul (axial_smooth _).continuous
  have hsmall : curve m < c-1+ε^2/2 := by
    have hx : curve m = -2*k*m^3 := by unfold curve axial; ring
    linarith [(lt_min_iff.mp hm).2]
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp
    ((hcur.tendsto m).eventually (eventually_lt_nhds hsmall))
  let d := min ρ (m/2) / 2
  have hd' : 0 < d := by unfold d; positivity
  have hu' : d < min ρ (m/2) := half_lt_self (by positivity)
  let R : Round := ⟨c,k,m,d,b,hc,hu,h₃,h₁,h₂,hd',(lt_min_iff.mp hu').2,hb,h₄,hl,hbq⟩
  refine ⟨R,rfl,R.small_of_window (lt_min_iff.mp hb').1 ?_⟩
  intro s hs
  change s ∈ Icc (m-d) (m+d) at hs
  apply hρ'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(lt_min_iff.mp hu').1,hs.1,hs.2]

end SphereQ.Lobes.Round
