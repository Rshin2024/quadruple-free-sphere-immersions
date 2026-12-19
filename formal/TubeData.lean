import Switch
import SphereCrossing
import SpherePath
import Routing

/-!
# Moving feet, solid charts and axis data for four-finger insertion

A station q is measured backwards from the moving center. The first
three poles have q = 0, and the fourth has q = -δ. Only the part of
each central axis after q = L/20 is subjected to the three routing
tests. Thus four axes may meet at the center. The protected radius is
L/12, inside the rigid interval of the shortened fourth arm.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


abbrev Time := ↥(Icc (0 : ℝ) 1)
abbrev J := Fin 4
abbrev Section := ℝ × P
abbrev Solid := J → ℝ → Section → Y
abbrev Feet := J → ℝ → P → S
abbrev Width := J → ℝ

def rad (L : ℝ) (i : J) := if i = 3 then L/10000 else L/100
def shift (L : ℝ) (i : J) := if i = 3 then L/10000 else 0

def projection (i : J) (X : Y) : ℝ :=
  ![-X.1,-X.2.1,-X.2.2,MarkedTips.diagProj X.1 X.2.1 X.2.2] i

def segment (L : ℝ) (stop : J → ℝ) : Set (J × ℝ) :=
  {c | c.2 ∈ Icc (L/20) (stop c.1)}

abbrev Core (L : ℝ) (stop : J → ℝ) := ↥(segment L stop)

theorem compact_core (L : ℝ) (stop : J → ℝ) : CompactSpace (Core L stop) := by
  apply isCompact_iff_compactSpace.mp
  have h : segment L stop = ⋃ i : J, Prod.mk i '' Icc (L/20) (stop i) := by
    ext c
    constructor
    · intro hc
      exact mem_iUnion.mpr ⟨c.1,c.2,hc,rfl⟩
    · intro hc
      obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hc
      exact hq
  rw [h]
  exact isCompact_iUnion (fun i => isCompact_Icc.image (continuous_const.prodMk continuous_id))

def onCore {L : ℝ} {stop : J → ℝ} (B : Solid) (t : ℝ) (c : Core L stop) : Y :=
  B c.val.1 t (c.val.2,0)

/-- A smooth inverse on the source near an interior point, in a
stereographic chart of the actual sphere. Its spatial rank will follow
from the immersion of the old surface and the foot identity. -/
def FootGerm (a : Feet) (i : J) (t : ℝ) (p : P) : Prop :=
  let y := a i t p
  ∃ β : ℝ × P → P, ContDiffAt ℝ ∞ β (t,ctr y) ∧ β (t,ctr y) = p ∧
    ∀ᶠ z in 𝓝 (t,ctr y), a i z.1 (β z) = param y z.2

/-- The raw sizes are independent of the final width. -/
structure Layout (L : ℝ) where
  positive : 0 < L
  stop : J → ℝ
  join : J → ℝ
  rim : J → ℝ
  long : ∀ i, L ≤ stop i
  room : ∀ i, 3*rad L i + join i < stop i + shift L i
  lower : ∀ i, 2*rad L i < join i
  upper : ∀ i, join i < rim i

/-- No conditions on the multiplicities, ranks or smoothness of a
resulting insertion are included in this input. The three exclusion
tests are solely on the central axes and the original map. -/
structure Data (F : Movie) (u : U) (L : ℝ) extends Layout L where
  foot : Feet
  foot_cont : ∀ i, Continuous (uncurry (foot i))
  foot_sep : ∀ t ∈ Icc (0:ℝ) 1, ∀ i p j r, ‖p‖ ≤ rim i → ‖r‖ ≤ rim j →
    foot i t p = foot j t r → i = j ∧ p = r
  inverse : ∀ t ∈ Icc (0:ℝ) 1, ∀ i p, ‖p‖ < rim i → FootGerm foot i t p
  tube : Solid
  smooth : ∀ i, ContDiff ℝ ∞ (uncurry (tube i))
  rank : ∀ t ∈ Icc (0:ℝ) 1, ∀ i q, q ∈ Icc (L/20) (stop i) →
    Injective (fderiv ℝ (tube i t) (q,0))
  base : ∀ t ∈ Icc (0:ℝ) 1, ∀ i p, ‖p‖ ≤ rim i → tube i t (stop i,p) = F t (foot i t p)
  ambient : ℝ → WallSwitch.Ambient
  read_cont : Continuous (fun z : ℝ × Y => (ambient z.1).toLocal z.2)
  port : J → ℝ → Section ≃L[ℝ] Y
  axial : ∀ t ∈ Icc (0:ℝ) 1, ∀ i z, projection i (port i t z) = z.1
  euclidean : ∀ t ∈ Icc (0:ℝ) 1, ∀ i z, normSq (port i t z) = z.1^2 + ‖z.2‖^2
  straight : ∀ t ∈ Icc (0:ℝ) 1, ∀ i z, z.1 ∈ Ioo (-(L/10)) (L/10) → ‖z.2‖ < L/10 →
    tube i t z = (ambient t).toWorld (port i t z)
  old_clear : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, (L/12)^2 < normSq ((ambient t).toLocal (F t x))
  end_clear : ∀ t ∈ Icc (0:ℝ) 1, ∀ i q, q ∈ Icc (L/10) (stop i) →
    (L/12)^2 < normSq ((ambient t).toLocal (tube i t (q,0)))
  inside : ∀ t ∈ Icc (0:ℝ) 1, ∀ i q, q ∈ Icc (L/20) (stop i) → tube i t (q,0) ∈ u
  reserved : ∀ t ∈ Icc (0:ℝ) 1, ∀ X, normSq X ≤ (L/12)^2 → (ambient t).toWorld X ∈ u
  compatible : ∀ t ∈ Icc (0:ℝ) 1,
    Routing.Compatible (F t) (onCore (L:=L) (stop:=stop) tube t)

variable {L : ℝ} {F : Movie} {u : U}

theorem rad_pos (hL : 0 < L) (i : J) : 0 < rad L i := by unfold rad; split <;> positivity
theorem rad_hi (hL : 0 < L) (i : J) : rad L i ≤ L/100 := by unfold rad; split <;> linarith
theorem shift_bound (hL : 0 < L) (i : J) : shift L i ∈ Icc 0 (L/10000) := by
  unfold shift
  split <;> constructor <;> linarith

theorem Layout.rim_pos (D : Layout L) (i : J) : 0 < D.rim i := by
  linarith [D.lower i,D.upper i,rad_pos D.positive i]

theorem Data.tube_smooth (D : Data F u L) (i : J) (t : ℝ) : ContDiff ℝ ∞ (D.tube i t) :=
  (D.smooth i).comp (f:=fun z => (t,z)) (contDiff_const.prodMk contDiff_id)

theorem clock_mem (t : ℝ) : Real.smoothTransition t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

end SphereQ.Tubes
end
