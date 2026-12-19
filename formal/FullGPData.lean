import SphereClassification
import EversionTraceVary
import AccessGeneric

/-!
# General position at every ordered multiple locus

In the incidence equations the unknowns are the common time, one
two-dimensional variable per preimage, and the common spatial value.
Regularity is required in every product of source charts. At an end
we require full rank even after freezing the common time.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

abbrev I := Icc (0:ℝ) 1
abbrev OpenI := Ioo (0:ℝ) 1
abbrev Variables (n : ℕ) := ℝ × (Fin n → P)
abbrev EndData (n : ℕ) := (Fin n → P) × Y
abbrev Configuration (n : ℕ) := ℝ × (Fin n → S)

variable {n : ℕ}

def Meets (f : Map) (p : Fin n → S) (y : Y) : Prop :=
  Injective p ∧ ∀ i, f (p i) = y

def ordered (F : Movie) (n : ℕ) : Set (Configuration n) :=
  {z | z.1 ∈ I ∧ ∃ y, Meets (F z.1) z.2 y}

def fixed (f : Map) (c : Fin n → S) (z : EndData n) : Equations n :=
  fun i => f (param (c i) (z.1 i)) - z.2

def Interior (F : Movie) (n : ℕ) : Prop :=
  ∀ (c : Fin n → S) (z : Data n), z.1 ∈ OpenI →
    Injective (points c z) → system F c z = 0 → Surjective (fderiv ℝ (system F c) z)

def Endpoint (f : Map) (n : ℕ) : Prop :=
  ∀ (c : Fin n → S) (z : EndData n), Injective (fun i => param (c i) (z.1 i)) →
    fixed f c z = 0 → Surjective (fderiv ℝ (fixed f c) z)

def Transverse (F : Movie) (t : ℝ) (p : Fin n → S) : Prop :=
  ∀ a : Fin n → World, ∃ w : World, ∀ i, ∃ v : Patch, tangent F t (p i) v = w + a i

def NoFive (F : Movie) : Prop :=
  ∀ t ∈ I, ∀ y, ∀ p : Fin 5 → S, ¬ Meets (F t) p y

structure Locus (F : Movie) (n : ℕ) : Prop where
  compact : IsCompact (ordered F n)
  smooth : ∀ c : Fin n → S, ContDiff ℝ ∞ (system F c)
  interior : Interior F n
  start : Endpoint (F 0) n
  finish : Endpoint (F 1) n
  dimension : finrank ℝ (Data n) = finrank ℝ (Equations n) + (4-n)

structure Generic (F : Movie) : Prop where
  regular : Regular F
  start : Free (F 0)
  finish : Free (F 1)
  initial : Access.Generic (F 0)
  final : Access.Generic (F 1)
  orderedLocus : ∀ n, 2 ≤ n → n ≤ 4 → Locus F n
  no_five : NoFive F
  ordinary : TransverseOn F 0 1

def counts (f g : Map) :=
  {n | ∃ F : Movie, Generic F ∧ F 0 = f ∧ F 1 = g ∧ (times F 0 1).ncard = n}

end SphereQ.FullGP
end
