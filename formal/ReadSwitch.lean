import ReadExit

/-!
# Reading the insertion after crossing one wall

The chosen ordinary label goes in slot zero and the bubble in slot
three. The two other ordinary labels retain their bits. The stationary
wall switch realizes both placements in one class, requiring uniqueness
only within the departure chamber.
-/

noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace SphereQ.Insertion
open Attachments (Kit Valid Fits Like Represents)
open Attachments.Pass (system)

variable {j k : Fin 4}

theorem slot_order (hne : j ≠ k) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = j ∧ π 3 = k := by
  let e := Equiv.swap (3 : Fin 4) k
  let m := e.symm j
  have h₃ : e 3 = k := Equiv.swap_apply_left _ _
  have hm : e m = j := e.apply_symm_apply _
  have hne' : (3 : Fin 4) ≠ m := fun h => hne (hm.symm.trans (by rw [← h,h₃]))
  refine ⟨(Equiv.swap 0 m).trans e,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,hm]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) hne',h₃]

theorem slot_count {d c : FourBits} {π : Equiv.Perm (Fin 4)} (hp : π 3 = k)
    (h₀ : d 0 = c (π 0)) (hs : ∀ i : Fin 3, d i.succ = c (π i.succ)) :
    count d = count c ∧ d 3 = c k := by
  have he : ∀ i : Fin 4, d i = c (π i) := Fin.cases h₀ hs
  exact ⟨Fintype.sum_equiv π _ _ (fun i => congrArg Bool.toNat (he i)),by rw [he,hp]⟩

theorem switch_slots (c : FourBits) (hne : j ≠ k) :
    ∃ s : Fin 3 → Bool, ∀ d : FourBits, (∀ i : Fin 3, d i.succ = s i) →
      (d 0 = c j → count d = count c ∧ d 3 = c k) ∧
      (d 0 = !(c j) → count d = count (flip c j) ∧ d 3 = flip c j k) := by
  obtain ⟨π,h₀,h₃⟩ := slot_order hne
  refine ⟨fun i => c (π i.succ),fun d hd => ⟨?_,?_⟩⟩
  · intro he
    exact slot_count h₃ (by rwa [h₀]) hd
  · intro he
    refine slot_count h₃ (by rwa [h₀,flip,Function.update_self]) ?_
    intro i
    have hne' : π i.succ ≠ j := by rw [← h₀]; exact π.injective.ne (Fin.succ_ne_zero i)
    rw [flip,Function.update_of_ne hne']
    exact hd i

variable {a : Y} {D : Operations a} {F : Map} {K : Kit} {w : Tubes.Width}
  {x z : Pointed a} {C : WallSwitch.Ambient} {L : ℝ} {y : S} {c : FourBits}

theorem read_across (hD : Reads D) (hu : LocalUnique a)
    (hx : At ({a}ᶜ) F x) (hK : Valid ({a}ᶜ) F K) (hw : Fits K w)
    (hz : Represents ({a}ᶜ) F K w z)
    (hs : count (K.bits F) = count c) (hb : K.bits F 3 = c k)
    (hne : j ≠ k) (H : WallSwitch.Wall F y ({a}ᶜ) C L)
    (hpath : ∀ s : Fin 3 → Bool,
      JoinedIn (({a}ᶜ : U) \ range F) K.center (system C y L s (c j)).center ∧
      JoinedIn (range F)ᶜ a (system C y L s (!(c j))).center) :
    z = D (count (flip c j)) (flip c j k) x := by
  obtain ⟨s,hslot⟩ := switch_slots c hne
  obtain ⟨z',hpass⟩ := Attachments.Pass.both_sides H hx.good isClosed_singleton.isOpen_compl s
  obtain ⟨h₁,hfit₁,_,_,hd₀,hd,hr₁⟩ := hpass (c j)
  obtain ⟨h₂,hfit₂,_,_,he₀,he,hr₂⟩ := hpass (!(c j))
  obtain ⟨hc₁,hb₁⟩ := (hslot _ hd).1 hd₀
  obtain ⟨hc₂,hb₂⟩ := (hslot _ he).2 he₀
  have hh : Like F K F (system C y L s (c j)) :=
    ⟨hs.trans hc₁.symm,hb.trans hb₁.symm⟩
  have heq := hu hx.good hK h₁ (hpath s).1 hw hfit₁ hz hr₁ hh
  have hout := hD hx h₂ (hpath s).2 hfit₂ hr₂
  rw [hc₂,hb₂] at hout
  exact heq.trans hout

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.read_across
