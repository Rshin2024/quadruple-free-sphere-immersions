import Tube
import Ortho

/-!
# One moving solid chart with prescribed endpoint germs

The product norm on Y is used for calculus and MarkedDisks.normSq for
the Euclidean geometry in the straightening chart. A port has a fixed
axial direction. Its angular phase is free at intermediate times.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


abbrev I := Icc (0:ℝ) 1
abbrev Axis := ℝ → ℝ → Y
abbrev Foot := ℝ → P → Y
abbrev Chart := Section → Y
abbrev Room := ℝ → WallSwitch.Ambient
abbrev Frame := P →L[ℝ] Y
abbrev Full := Section →L[ℝ] Y
abbrev Port := Section ≃L[ℝ] Y
abbrev Solid := ℝ → Chart

def columns (v : Y) (E : Frame) : Full :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coprod E

theorem columns_apply (v : Y) (E : Frame) (z : Section) :
    columns v E z = z.1 • v + E z.2 := rfl

def velocity (A : Axis) (t q : ℝ) := deriv (A t) q

def plane (B : Chart) (q : ℝ) : Frame := fderiv ℝ (fun p => B (q,p)) 0

structure Euclidean (d : Y) (T : Port) : Prop where
  length : ∀ z, MarkedDisks.normSq (T z) = z.1^2 + ‖z.2‖^2
  axis : ∀ q, T (q,0) = q • d

def Straight (C : WallSwitch.Ambient) (d : Y) (r : ℝ) (B : Chart) : Prop :=
  ∃ T : Port, Euclidean d T ∧
    ∀ z : Section, |z.1| ≤ r → ‖z.2‖ ≤ r → B z = C.toWorld (T z)

structure End (A : Axis) (H : Foot) (room : Room) (d : Y) (b c t : ℝ) (B : Chart) : Prop where
  smooth : ContDiff ℝ ∞ B
  axis : ∀ q ∈ I, B (q,0) = A t q
  foot : ∀ p, ‖p‖ ≤ c → B (1,p) = H t p
  rank : ∀ q ∈ I, Injective (fderiv ℝ B (q,0))
  straight : Straight (room t) d b B

structure Input (A : Axis) (H : Foot) (B₀ B₁ : Chart) (room : Room) (d : Y)
    (b c : ℝ) : Prop where
  start_pos : 0 < b
  foot_pos : 0 < c
  unit : MarkedDisks.normSq d = 1
  axes : ContDiff ℝ ∞ (uncurry A)
  feet : ContDiff ℝ ∞ (uncurry H)
  world : ContDiff ℝ ∞ (fun z : ℝ × Y => (room z.1).toWorld z.2)
  local_map : ContDiff ℝ ∞ (fun z : ℝ × Y => (room z.1).toLocal z.2)
  speed : ∀ t ∈ I, ∀ q ∈ I, velocity A t q ≠ 0
  start : ∀ t ∈ I, ∀ q, |q| ≤ b → A t q = (room t).toWorld (q • d)
  finish : ∀ t ∈ I, H t 0 = A t 1
  transverse : ∀ t ∈ I, Injective (columns (velocity A t 1) (fderiv ℝ (H t) 0))
  left : End A H room d b c 0 B₀
  right : End A H room d b c 1 B₁

structure Output (A : Axis) (H : Foot) (B₀ B₁ : Chart) (room : Room) (d : Y)
    (c r : ℝ) (B : Solid) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry B)
  left : B 0 = B₀
  right : B 1 = B₁
  axis : ∀ t ∈ I, ∀ q ∈ I, B t (q,0) = A t q
  foot : ∀ t ∈ I, ∀ p, ‖p‖ ≤ c → B t (1,p) = H t p
  rank : ∀ t ∈ I, ∀ q ∈ I, Injective (fderiv ℝ (B t) (q,0))
  straight : ∀ t ∈ I, Straight (room t) d r (B t)

theorem zero_mem : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
theorem one_mem : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩

end SphereQ.Sleeves
end
