import ConvertEvent
import Mount

/-!
# The same placement in the physical coordinates of a mounted test

The event inverse is followed by translation to the experiment value
and the ambient mounting chart. The sphere source remains unchanged.
In particular the feet belong to the original labelled patches and the
centre is exactly the point used in the exterior access calculation.
-/

noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (World Covered UniqueEvent eventTime)
open TestSpheres (AuxiliaryChart Param Ready eventOrder)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (Valid Sized Fits Represents)
open Mount (Window Index study atCenter)

variable {f : Map} {x : S} {u : U} {n : ℕ} {g : Fin n → Fin 5}
    {l : Fin 4 → Fin n} {k : Fin 4} {b : Mount.Signs} {γ : ℝ → Param} {X : Y}
    (W : Window f x u) (M : AuxiliaryChart g (b ∘ g) l k γ X)

def mountedChart (L : ℝ) : WallSwitch.Ambient where
  toWorld Z := W.world (X + M.ψ (window L,Z))
  toLocal Z := M.χ (window L,W.localPoint Z-X)
  smooth := W.world_chart.smooth.comp (physical M.ambient X (window L)).smooth
  inverse_smooth := (physical M.ambient X (window L)).inverse_smooth.comp W.local_chart.smooth
  left Z := by
    change M.χ (window L,W.localPoint (W.world (X + M.ψ (window L,Z))) - X) = Z
    rw [W.local_world,add_sub_cancel_left,M.ambient.right]
  right Z := by
    change W.world (X + M.ψ (window L,M.χ (window L,W.localPoint Z-X))) = Z
    rw [M.ambient.left,add_sub_cancel,W.world_local]

def orderedLabel (j : J) : Fin 5 := g (eventOrder l k (M.q j))

def mountedKit (L : ℝ) (α : Placement) :=
  kit (mountedChart W M L) M.a L α

theorem mounted_center (L : ℝ) (α : Placement) :
    (mountedKit W M L α).center = W.world (atCenter M L) := by
  rw [mountedKit,kit_center]
  rfl

theorem mounted_old (L : ℝ) :
    (mountedChart W M L).toWorld ∘ W.orderedMovie (b := b) M L 2 =
      W.run 0 n γ b (window L) := by
  funext y
  have he := W.restore_old (b := b) M L 2 y
  rw [Mount.Window.restore,right_clock] at he
  exact he

theorem mounted_new (L η : ℝ) :
    (mountedChart W M L).toWorld ∘
      insertAt (W.orderedMovie (b := b) M L) (W.coding (b := b) M L) L η M.a =
        W.insertion (b := b) M L η := rfl

structure Mounted (L : ℝ) (α : Placement) : Prop where
  coverage : Covered (W.orderedMovie (b := b) M L)
    (W.patchSet (g ∘ eventOrder l k) ∘ M.q) M.a L
  feet : Feet (W.coding (b := b) M L) L α
  valid : Valid u (W.run 0 n γ b (window L)) (mountedKit W M L α)
  sized : Sized u (W.run 0 n γ b (window L)) (mountedKit W M L α) (join L) L
  fits : Fits (mountedKit W M L α) (join L)
  center : (mountedKit W M L α).center = W.world (atCenter M L)
  apply : ∀ η, widthOK L η →
    (mountedKit W M L α).apply (W.run 0 n γ b (window L)) (join L) L η =
      W.insertion (b := b) M L η


variable {L : ℝ} {α : Placement}

theorem mounted (hf : Imm f) (hg : Index n g) (hl : Injective l)
    (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g (eventOrder l k) γ X)
    (hu : UniqueEvent (W.localMovie n γ b X)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ α : Placement, Mounted W M L α := by
  filter_upwards [W.coverage (b := b) M hf hg hl hc hp hx ho hu,
    W.restored_window (b := b) M hx] with L h hwin
  have hin : Inside u (mountedChart W M L) L := by
    intro y hy
    have he := hwin 2 y hy
    rw [right_clock] at he
    exact he
  have hs : Regular (W.orderedMovie (b := b) M L) :=
    (W.local_regular hf hc hp n b X).straight M.ambient L
  obtain ⟨α,hα,hv,hsz,hfit,he⟩ := convert h (hs.2 2) hin
  rw [mounted_old] at hv hsz
  refine ⟨α,h,hα,hv,hsz,hfit,mounted_center W M L α,?_⟩
  intro η hη
  rw [← mounted_old W M L,← mounted_new W M L η]
  exact he η hη

theorem Mounted.label (h : Mounted W M L α) (i : J) (p : P) (hp : ‖p‖ ≤ L) :
    W.label (α i p) = some (orderedLabel M i) := by
  have hh := (h.coverage.code_iff.mp (h.feet.code i p hp)).2.1
  rw [label_mark] at hh
  exact hh

theorem Mounted.represents (h : Mounted W M L α) (hu : IsOpen u)
    (hgood : Good u (W.run 0 n γ b (window L)))
    (hr : W.Replaced (b := b) M L) {z : Classes u}
    (hz : At u (W.run 0 n γ b (-window L)) z) :
    Represents u (W.run 0 n γ b (window L)) (mountedKit W M L α) (join L) z := by
  apply h.sized.identify h.valid hgood hu
  filter_upwards [widths h.sized.positive] with η hη
  rw [h.apply _ hη]
  exact hz.transport (Mount.Window.Replaced.joined W M hr hη)

end SphereQ.Convert
end
#print axioms SphereQ.Convert.mounted
#print axioms SphereQ.Convert.Mounted.represents
