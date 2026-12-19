import ConvertSigns
import RelationData

/-!
# The signed placements of the four- and five-sphere comparisons

The central orientation correction can permute the three retained
sheets. The count of inward signs and the bit of the selected bubble
are invariant under this reordering. The equalities here are on the
actual sphere before passing to immersion classes.
-/

noncomputable section
open Set Filter Function ChartMovie
open ChartMovie.Crossing (UniqueEvent)
open TestSpheres (AuxiliaryChart Param Ready eventOrder Scale firstFour priorFour priorFive)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J)
open Attachments (Valid Sized Fits Kit twist)
open Insertion (assign count FourBits fourIn fiveIn)
open Mount (Window Index study atCenter)

structure Converted (u : U) (F : Map) (G : ℝ → Map) (Y₀ : Y)
    (c : FourBits) (k : Fin 4) (L : ℝ) (K : Kit) : Prop where
  valid : Valid u F K
  sized : Sized u F K (join L) L
  fits : Fits K (join L)
  center : K.center = Y₀
  signs : count (K.bits F) = count c
  bubble : K.bits F 3 = c k
  apply : ∀ η, widthOK L η → K.apply F (join L) L η = G η

variable {f : Map} {x : S} {u : U} {n : ℕ} {g : Fin n → Fin 5}
    {l : Fin 4 → Fin n} {k : Fin 4} {b : Mount.Signs} {γ : ℝ → Param} {X : Y}
    (W : Window f x u) (M : AuxiliaryChart g (b ∘ g) l k γ X)

theorem convert_test (hf : Imm f) (hg : Index n g) (hl : Injective l)
    (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g (eventOrder l k) γ X)
    (hu : UniqueEvent (W.localMovie n γ b X)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ K, Converted u (W.run 0 n γ b (window L))
      (W.insertion (b := b) M L) (W.world (atCenter M L))
      (assign twist x b ∘ (g ∘ l)) k L K := by
  filter_upwards [signed_mounted W M hf hg hl hc hp hx ho hu] with L h
  obtain ⟨α,hα,hbit,h₃⟩ := h
  refine ⟨mountedKit W M L α,hα.valid,hα.sized,hα.fits,hα.center,?_,h₃,hα.apply⟩
  unfold count
  apply Fintype.sum_equiv (M.q.trans (TestSpheres.reorder k))
  intro j
  exact congrArg Bool.toNat (hbit j).eq

variable {a : Y} {r : ℝ} {s : Bool}

theorem four (W : Window f x ({a}ᶜ)) (hf : Good ({a}ᶜ) f) (h : Scale r)
    (M : Window.FourChart r s b k) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ K, Converted ({a}ᶜ) (fourIn W r s b L)
      (W.insertion (b := b) M L) (W.world (atCenter M L))
      (assign twist x b ∘ firstFour) k L K :=
  convert_test W (b := b) M hf.imm Mount.index_four injective_id
    (TestSpheres.priorFour_smooth r s) (fun _ => h.four_ready _) Mount.origin_study
    (TestSpheres.priorFour_only r s (TestSpheres.reorder k)) (W.unique_four hf.free h s b)

theorem five (W : Window f x ({a}ᶜ)) (hf : Good ({a}ᶜ) f) (h : Scale r)
    {i : Fin 5} (M : Window.FiveChart r s i b k) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ K, Converted ({a}ᶜ) (fiveIn W r s i b L)
      (W.insertion (b := b) M L) (W.world (atCenter M L))
      (assign twist x b ∘ i.succAbove) k L K :=
  convert_test W (b := b) M hf.imm Mount.index_five Fin.succAbove_right_injective
    (TestSpheres.priorFive_smooth r s i) (fun _ => h.loop_ready _) (Mount.crossing_study h s i)
    (h.priorFive_only s i (TestSpheres.reorder k)) (W.unique_five hf.free h s i b)

end SphereQ.Convert
end
#print axioms SphereQ.Convert.crossing_kit
#print axioms SphereQ.Convert.four
#print axioms SphereQ.Convert.five
