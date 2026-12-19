import DescentChamber

/-!
# From pointed uniqueness to cancellation on the actual class space

Only the trace over [0,1] is needed. Pick a single omission outside
that compact trace. At each end, perturb within the open target missing
both the omission and the endpoint's original center. This permits the
wall walk on a generic immersion while retaining the comparison with
the original pointed background.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ
open Attachments (Kit Fits Valid Represents)
open Tubes (Width)


variable {f g : Map} {a b : Y} {x y z : C}

/-- No genericity assumptions on either original placement. -/
theorem PointedUnique.compare (hp : PointedUnique) (hf : Good univ f)
    (hg : Good univ g) (h : Joined univ f g)
    (hx : Descent.Carries f a x) (hy : Descent.Carries g b y) : x = y := by
  obtain ⟨p,hp'⟩ := Descent.trace_omit h
  have he : p ∉ range f ∧ p ∉ range g := by
    obtain ⟨F,hF,rfl,rfl⟩ := hp'
    exact ⟨fun ⟨q,hq⟩ => (hF.good 0).inside q hq,fun ⟨q,hq⟩ => (hF.good 1).inside q hq⟩
  obtain ⟨f',hf',hx'⟩ := Descent.generic_transfer hp hf hx he.1
  obtain ⟨g',hg',hy'⟩ := Descent.generic_transfer hp hg hy he.2
  exact Descent.compare hp (hf'.symm.trans (hp'.trans hg')) hx' hy'

theorem PointedUnique.applied (hp : PointedUnique)
    (h : Applied univ x y) (h' : Applied univ x z) : y = z := by
  obtain ⟨f,hf,K,hK,j,hj,hy⟩ := h
  obtain ⟨g,hg,N,hN,k,hk,hz⟩ := h'
  exact hp.compare hf.good hg.good ((at_iff hf hg).mpr rfl)
    (Descent.carries_center hK hj hy) (Descent.carries_center hN hk hz)

theorem PointedUnique.cancellation (hp : PointedUnique) : Cancellation :=
  fun _ _ _ h h' => hp.applied h.1 h'.1

theorem PointedUnique.components (hp : PointedUnique) (hs : Separation) :
    TwoPathComponents := hp.cancellation.components hs

end SphereQ
end
#print axioms SphereQ.PointedUnique.applied
#print axioms SphereQ.PointedUnique.cancellation
#print axioms SphereQ.PointedUnique.components
