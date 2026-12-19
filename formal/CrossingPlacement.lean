import ConvertEvent
import GP

/-!
# Extracting full stationary tube data at every crossing

In the refined relation the base is listed first, followed by the
inserted class. Both comparisons are obtained at one arbitrarily small
scale, by using the event and its time reversal. The edge records the
whole tail of decreasing assembly sizes and widths.
-/
noncomputable section
open Set Filter Function ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ
open Attachments (Kit Valid Fits Represents)

def Applied (u : U) (x y : Classes u) : Prop :=
  ∃ f : Map, At u f x ∧ ∃ K : Kit, Valid u f K ∧
    ∃ j : Tubes.Width, Fits K j ∧ Represents u f K j y

def Reciprocal (u : U) (x y : Classes u) : Prop := Applied u x y ∧ Applied u y x

variable {u : U} {F : Movie} {a b : ℝ}

theorem placement_rule (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    (ht : TransverseOn F a b) : LocalRule u F a b (Reciprocal u) := by
  intro t hi
  obtain ⟨y,p,A,ho⟩ := ht t hi
  have hy : y ∈ u := ho.value 0 ▸ hF t (p 0)
  let ε := fun _ : Fin 3 => (1:ℝ)
  obtain ⟨M⟩ := ho.model h (ε:=ε) (fun _ => Or.inr rfl)
  have hr := h.reverseAt t
  have hover := ho.reverse h
  have hfr : ∀ s x, reverseAt F t s x ∈ u := fun _ _ => hF _ _
  obtain ⟨N⟩ := hover.model hr M.octant
  refine ⟨y,p,A,ho,ε,M,?_⟩
  filter_upwards [Convert.crossing_kit M h ho hu hF,
    Convert.crossing_kit N hr hover hu hfr,detour_properties h M hu hy hF]
    with L hM hN hd
  obtain ⟨α,hα,_,h₁⟩ := hM
  obtain ⟨β,hβ,_,h₂⟩ := hN
  have hL := hα.positive
  have he : widthOK L (L/2000000) := ⟨by positivity,by linarith⟩
  refine ⟨_,he,fun x z hx hz => ?_⟩
  obtain ⟨ha,h0,h1,_⟩ := hd hL _ he
  have hv : At u (F (t-window L)) x :=
    hx.transport (by rw [← h0,← h1]; exact Joined.of_times ha _ _)
  refine ⟨⟨_,?_,_,hβ.valid,_,hβ.fits,h₂ z ?_⟩,⟨_,hz,_,hα.valid,_,hα.fits,h₁ x hv⟩⟩
  · simpa only [zero_add,reverseAt] using hv
  · simpa [reverseAt] using hz

theorem placement_chain (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    {x z : Classes u} (hab : a ≤ b) (ht : TransverseOn F a b)
    (hx : At u (F a) x) (hz : At u (F b) z) :
    Chain (Reciprocal u) (times F a b).ncard x z :=
  chain_of_local h hu hF hab ht (placement_rule h hu hF ht) hx hz

theorem placement_connected (x z : C) : ∃ n, Chain (Reciprocal univ) n x z := by
  obtain ⟨f,hf⟩ := exists_representative x
  obtain ⟨g,hg⟩ := exists_representative z
  obtain ⟨H,hr,h0,h1⟩ := smale f.property.imm g.property.imm
  obtain ⟨G,hg',hin,ht,he0,he1⟩ := general_position_fixed hr isOpen_univ
    (fun _ _ => mem_univ _) (by rw [h0]; exact f.property.free) (by rw [h1]; exact g.property.free)
  exact ⟨_,placement_chain hg' isOpen_univ hin zero_le_one ht
    (by rw [he0,h0]; exact ⟨f.property,hf⟩) (by rw [he1,h1]; exact ⟨g.property,hg⟩)⟩

end SphereQ
end
#print axioms SphereQ.placement_rule
#print axioms SphereQ.placement_chain
#print axioms SphereQ.placement_connected
