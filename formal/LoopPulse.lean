import LoopData
import Spin
import Ortho

/-!
# A based loop of nonzero quaternions on the sphere

The atom is the product of two quaternionic half turns, with axes u
and x. Its image hits the negative real ray just at t = 1/2 and x = u
in the open time interval. The induction interface separates the
decomposition of quaternionic maps from realization by immersions.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


abbrev QuaternionPath := ℝ → S → W

def quat (r : ℝ) (v : V) : W := WithLp.toLp 2 ![r,v 0,v 1,v 2]
def imag (q : W) : V := WithLp.toLp 2 ![q 1,q 2,q 3]

def atom (u : S) (t : ℝ) (x : S) : W :=
  let a := Real.cos (Real.pi*t)
  let b := Real.sin (Real.pi*t)
  quat (a^2 - b^2 * ⟪u.val,x.val⟫)
    ((a*b) • (u.val+x.val) + b^2 • Orthogonalize.wedge u.val x.val)

structure QuaternionLoop (q : QuaternionPath) : Prop where
  smooth : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q)
  nonzero : ∀ t x, q t x ≠ 0
  start : ∀ x, q 0 x = identitySpin
  finish : ∀ x, q 1 x = identitySpin

def Linked (q r : QuaternionPath) : Prop :=
  ∃ h : Params × S → W, ContMDiff Box 𝓘(ℝ,W) ∞ h ∧
    (∀ z, h z ≠ 0) ∧
    (∀ t x, h ((0,t),x) = q t x) ∧ (∀ t x, h ((1,t),x) = r t x) ∧
    (∀ s x, h ((s,0),x) = identitySpin) ∧ (∀ s x, h ((s,1),x) = identitySpin)

def cut (q : QuaternionPath) (a b t : ℝ) : S → W := q ((1-t)*a+t*b)
def backward (q : QuaternionPath) : QuaternionPath := fun t => q (1-t)
def still : QuaternionPath := fun _ _ => identitySpin

structure PulseRules (P : QuaternionPath → Prop) : Prop where
  constant : P still
  basic : ∀ u : S, P (atom u)
  reverse : ∀ {q}, QuaternionLoop q → P q → P (backward q)
  change : ∀ {q r}, QuaternionLoop q → QuaternionLoop r → Linked q r → P q → P r
  split : ∀ {q}, QuaternionLoop q → ∀ a ∈ Ioo (0:ℝ) 1,
    (∀ x, q a x = identitySpin) → P (cut q 0 a) → P (cut q a 1) → P q

def PulseInduction : Prop :=
  ∀ P : QuaternionPath → Prop, PulseRules P → ∀ q, QuaternionLoop q → P q

end SphereQ.Loops
end
