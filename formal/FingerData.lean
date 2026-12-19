import LayoutProfile
import PlacementClass
import MarkedTimeData
import SphereUpper

/-!
# A single finger at a marked triple

The coordinate q runs from the center towards the foot. The chart
need only be embedded on the reserved tip ball, a closed thin tube and
the attaching disk. No normal or conormal of the tube is compared
with the three tangent planes of the marked triple.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Tubes (Section)

abbrev I := Icc (0:ℝ) 1

structure Shape where
  radius : ℝ
  width : ℝ
  stop : ℝ
  rim : ℝ
  elbow : ℝ
  reserve : ℝ
  sizes : MarkedRound.Sizes radius width elbow (stop+radius) rim
  fits : radius < reserve
  long : reserve ≤ stop

def Shape.solid (K : Shape) := {z : Section |
  z.1^2 + ‖z.2‖^2 < K.reserve^2 ∨
  (z.1 ∈ Icc 0 K.stop ∧ (‖z.2‖ ≤ 2*K.width ∨ z.1 = K.stop ∧ ‖z.2‖ ≤ K.rim))}

def Three (f : Map) (y : Y) :=
  ∃ p : Fin 3 → S, Injective p ∧ ∀ i, f (p i) = y

structure Mark (f : Map) (y : Y) (p : Fin 3 → S) : Prop where
  distinct : Injective p
  value : ∀ i, f (p i) = y
  full : ∀ x, f x = y → ∃ i, x = p i
  transverse : ∀ w : Y,
    (∀ i, ∃ v : P, fderiv ℝ (f ∘ param (p i)) 0 v = w) → w = 0

/-- The thickness assumptions concern solid neighborhoods of the
new disk and the original immersed sphere. -/
structure Data (u : U) (f : Map) extends Shape where
  good : Good u f
  foot : P → S
  smooth_foot : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ foot
  injective : InjOn foot (closedBall 0 rim)
  tube : Section → Y
  smooth : ContDiff ℝ ∞ tube
  rank : ∀ z ∈ toShape.solid, Injective (fderiv ℝ tube z)
  embedded : InjOn tube toShape.solid
  inside : ∀ z ∈ toShape.solid, tube z ∈ u
  base : ∀ p, ‖p‖ ≤ rim → tube (stop,p) = f (foot p)
  points : Fin 3 → S
  mark : Mark f (tube 0) points
  clearance : ∀ z ∈ toShape.solid, Three f (tube z) → z = 0

def Round {u : U} {f : Map} (K : Data u f) :=
  ∃ T : Section ≃L[ℝ] Y, (∀ z, normSq (T z) = z.1^2 + ‖z.2‖^2) ∧
    ∀ z : Section, z.1^2 + ‖z.2‖^2 < K.reserve^2 → K.tube z = K.tube 0 + T z

variable {u : U} {f : Map}

namespace Shape
variable (K : Shape)

theorem positive : 0 < K.radius := K.sizes.pos
theorem wpos : 0 < K.width := K.sizes.width
theorem jpos : 0 < K.elbow := by linarith [K.sizes.join,K.positive]
theorem rpos : 0 < K.rim := by linarith [K.sizes.rim,K.wpos,K.jpos]
theorem reserve_pos : 0 < K.reserve := K.positive.trans K.fits
theorem stop_pos : 0 < K.stop := K.reserve_pos.trans_le K.long

theorem center : (0:Section) ∈ K.solid :=
  .inl (by simpa using sq_pos_of_pos K.reserve_pos)

theorem ground {p : P} (hp : ‖p‖ ≤ K.rim) : (K.stop,p) ∈ K.solid :=
  .inr ⟨⟨K.stop_pos.le,le_rfl⟩,.inr ⟨rfl,hp⟩⟩

end Shape

def cap (ρ η j d : ℝ) := MarkedRound.model ρ η j (d+ρ)
def surface (m : Meridian) (w : ℝ) (p : P) : Section :=
  ((revolve m p).2-w,(revolve m p).1)
def Shape.initial (K : Shape) :=
  surface (cap K.radius K.width K.elbow K.stop) K.radius

def Data.uses (K : Data u f) (x : S) (p : P) := ‖p‖ < K.rim ∧ K.foot p = x

def Data.plug (K : Data u f) (A : P → Section) : Map := by
  classical
  exact fun x => if he : ∃ p, K.uses x p then K.tube (A he.choose) else f x

def Data.bubble (K : Data u f) : Map := K.plug K.initial

end SphereQ.Finger
end
