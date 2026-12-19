import Zoom
import Read
import Descent

/-!
# From normalized transport to cancellation

The graph of realizable pointed insertions at a fixed count and bubble
sign is single-valued by transport. Extend this partial operation by
the identity where no representative was given. The test sphere
evaluations determine the relations and eliminate the sign dependence.
-/
noncomputable section
open Set Filter Function
namespace SphereQ
open Attachments (NormalizedTransport Valid Fits Kit Represents Like trace_pointed trace_static)
open Insertion (Pointed Operations Reads LocalUnique count)

namespace Reduction

variable {a : Y} {x y z : Pointed a} {m : ℕ} {b : Bool}

def Realized (a : Y) (m : ℕ) (b : Bool) (x z : Pointed a) : Prop :=
  ∃ f : Map, ∃ K : Kit, ∃ j : Tubes.Width,
    At {a}ᶜ f x ∧ Valid {a}ᶜ f K ∧ JoinedIn (range f)ᶜ a K.center ∧
    Fits K j ∧ Represents {a}ᶜ f K j z ∧ count (K.bits f) = m ∧ K.bits f 3 = b

theorem unique (hn : NormalizedTransport a)
    (hy : Realized a m b x y) (hz : Realized a m b x z) : y = z := by
  obtain ⟨f,K,j,hf,hK,hc,hj,hy,hm,hb⟩ := hy
  obtain ⟨g,N,k,hg,hN,hd,hk,hz,hm',hb'⟩ := hz
  have he : Like f K g N := ⟨hm.trans hm'.symm,hb.trans hb'.symm⟩
  exact hn.like hK hN he hj hk hy hz
    (trace_pointed hf.good hg.good ((at_iff hf hg).mpr rfl) hc hd)

def action (a : Y) : Operations a := by
  classical
  exact fun m b x => if h : ∃ z, Realized a m b x z then h.choose else x

theorem reads (hn : NormalizedTransport a) : Reads (action a) := by
  intro f K j x z hf hK hc hj hz
  have h : Realized a (count (K.bits f)) (K.bits f 3) x z :=
    ⟨f,K,j,hf,hK,hc,hj,hz,rfl,rfl⟩
  have he : ∃ y, Realized a (count (K.bits f)) (K.bits f 3) x y := ⟨z,h⟩
  rw [action,dif_pos he]
  exact unique hn h he.choose_spec

theorem local_unique (hn : NormalizedTransport a) : LocalUnique a := by
  intro f K N j k x y hf hK hN hc hj hk hx hy he
  exact hn.like hK hN he hj hk hx hy
    (trace_static hf (hc.mono (fun _ h => h.2)))

theorem pointed (hn : ∀ a, NormalizedTransport a) : PointedUnique := by
  intro a f g K N j k x y hf hg hfg hK hN hp hq hj hk hx hy
  obtain ⟨z,hz⟩ := At.exists hf
  have hD : Reads (action a) := reads (hn a)
  have hu : LocalUnique a := local_unique (hn a)
  rw [hD hz hK hp hj hx,hD (hz.transport hfg) hN hq hk hy,
    hD.common hu (K.bits f) 3,hD.common hu (N.bits g) 3]

end Reduction

theorem cancellation_of_normalized (hn : ∀ a, Attachments.NormalizedTransport a) : Cancellation :=
  (Reduction.pointed hn).cancellation

end SphereQ
end
#print axioms SphereQ.Reduction.reads
#print axioms SphereQ.Reduction.pointed
#print axioms SphereQ.cancellation_of_normalized
