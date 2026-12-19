import ConvertKit

/-!
# Exact equality on the parametrized sphere

The old chart code and the independent foot coding select the same
source point throughout each open foot. Outside the feet the terminal
meridians are flat, so the comparison holds also at the four seams.
-/

noncomputable section
open Set Filter Function ChartMovie ChartMovie.Pasting MarkedDisks
open ChartMovie.Crossing (Covered codes)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Section Width Placement)
open Attachments (Kit Valid Sized Fits Represents)
open WallSwitch (Ambient)

variable {C : Ambient} {a : Fin 3 → ℝ} {L η : ℝ} {α : Placement}
  {F : Movie} {U : J → Set S} {u : SphereQ.U} {c : Codes}

theorem Feet.tag (h : Feet c L α) {x : S} {i : J} {p : P} :
    Tubes.coding α (rim L) x = some (i,p) ↔ ‖p‖ < L ∧ α i p = x := by
  unfold Tubes.coding
  split
  · rename_i hh
    rw [Option.some.injEq]
    constructor
    · intro he
      have he' := hh.choose_spec
      rw [he] at he'
      exact he'
    · rintro ⟨hp,hx⟩
      have he := h.disjoint hh.choose.1 hh.choose.2 i p hh.choose_spec.1.le hp.le
        (hh.choose_spec.2.trans hx.symm)
      exact Prod.ext he.1 he.2
  · rename_i hh
    exact iff_of_false (by simp) (fun hv => hh ⟨(i,p),hv⟩)

theorem Feet.unchanged (h : Feet c L α) (hc : Chart F c a L)
    (ha : signOK a) (hL : 0 < L) (he : widthOK L η) {x : S}
    (hx : Tubes.coding α (rim L) x = none) :
    insertAt F c L η a x = F 2 x := by
  unfold insertAt paste
  cases ht : c 2 x with
  | none => rfl
  | some q =>
    obtain ⟨i,p,rfl⟩ := mark_onto L q
    have hp : L ≤ ‖p‖ := by
      by_contra! hsmall
      have hfoot := (hc.iso 2).unique _ _ _ (h.code i p hsmall.le) ht
      have heq := h.tag.mpr ⟨hsmall,hfoot⟩
      rw [hx] at heq
      contradiction
    change target a L η (mark L i p) = F 2 x
    rw [terminal_flat ha hL he i hp]
    exact ((hc.iso 2).original _ _ ht).symm

theorem terminal_equality (h : Feet c L α) (hc : Chart F c a L)
    (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (C : Ambient) :
    (kit C a L α).apply (C.toWorld ∘ F 2) (join L) L η = C.toWorld ∘ insertAt F c L η a := by
  funext x
  unfold Kit.apply kit
  simp only [Tubes.attach,Function.comp_apply]
  cases hx : Tubes.coding α (rim L) x with
  | none => rw [h.unchanged hc ha hL he hx]
  | some z =>
    obtain ⟨i,p⟩ := z
    obtain ⟨hp,rfl⟩ := h.tag.mp hx
    change C.toWorld (solid a L i (sectionAt L η i p)) = C.toWorld (insertAt _ _ _ _ _ _)
    rw [terminal_disk,insertAt,paste,h.code i p hp.le]
    rfl

/-- A single placement and join function work for every allowed width. -/
theorem convert (h : Covered F U a L) (hf : Imm (F 2)) (hu : Inside u C L) :
    ∃ α : Placement, Feet (codes F U a L) L α ∧
      Valid u (C.toWorld ∘ F 2) (kit C a L α) ∧
      Sized u (C.toWorld ∘ F 2) (kit C a L α) (join L) L ∧
      Fits (kit C a L α) (join L) ∧
      ∀ η, widthOK L η →
        (kit C a L α).apply (C.toWorld ∘ F 2) (join L) L η =
          C.toWorld ∘ insertAt F (codes F U a L) L η a := by
  obtain ⟨α,hα⟩ := feet_exist h hf
  exact ⟨α,hα,kit_valid h hu hα,kit_sized h hu α,kit_fits h hu α,
    fun _ he => terminal_equality hα h.chart h.signs h.positive he C⟩

end SphereQ.Convert
end
#print axioms SphereQ.Convert.terminal_equality
#print axioms SphereQ.Convert.convert
