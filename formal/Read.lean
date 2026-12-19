import ReadEvaluate
import Relation

/-!
# From geometric placement comparison to the pointed test evaluations

The three fields of Evaluate are consequences of reading stationary
placements in the chamber of the puncture and comparing like placements
in a single chamber of one fixed background. All signs use the physical
orientation corrections of the actual foot charts.
-/

noncomputable section
open Set Filter Function
open scoped Topology
namespace SphereQ.Insertion
open Attachments (twist)
open TestSpheres (Scale)
open Mount (Window Signs)

variable {a : Y} {D : Operations a}

theorem Reads.evaluate (hD : Reads D) (hU : LocalUnique a) : Evaluate D twist := by
  constructor
  · intro f x W hf _ r hr s b k _ M
    filter_upwards [Convert.four W hf hr M] with L hL
    intro _ hpath
    obtain ⟨K,hK⟩ := hL
    exact read_exterior hD hK hpath
  · intro f x W hf _ r hr s i b k _ M
    filter_upwards [Convert.five W hf hr M] with L hL
    intro _ hpath
    obtain ⟨K,hK⟩ := hL
    exact read_exterior hD hK hpath
  · intro f x W hf _ r hr s i b k _ j hj hb M
    filter_upwards [Convert.five W hf hr M,Mount.five_center_air hr M] with L hL hair
    intro _ hpass
    obtain ⟨K,hK⟩ := hL
    obtain ⟨t,ht⟩ := hpass
    exact read_interior hD hU hf.imm (hr.loop_ready _) hair hK ht hj hb

theorem Reads.collapse (hD : Reads D) (hU : LocalUnique a) :
    Involutive (D 0 false) ∧ ∀ m β, Available m β → D m β = D 0 false :=
  Insertion.collapse (hD.evaluate hU)

theorem Reads.common (hD : Reads D) (hU : LocalUnique a) (c : FourBits) (k : Fin 4) :
    D (count c) (c k) = D 0 false := (hD.evaluate hU).common c k

theorem Reads.cancel (hD : Reads D) (hU : LocalUnique a)
    (c d : FourBits) (k l : Fin 4) (x : Pointed a) :
    D (count c) (c k) (D (count d) (d l) x) = x :=
  (hD.evaluate hU).cancel c d k l x

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.Reads.evaluate
#print axioms SphereQ.Insertion.Reads.collapse
#print axioms SphereQ.Insertion.Reads.cancel
