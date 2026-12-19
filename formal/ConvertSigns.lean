import ConvertResidual
import ConvertPressure

/-!
# Physical signs of the mounted event placement

The radial ray is the actual transported exterior direction at the
old source lift. Its derivative pairs positively with the residual.
Combining the measured determinant with the incoming side calculation
gives all four signs in the order of the stationary placement.
-/

noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (UniqueEvent)
open TestSpheres (AuxiliaryChart Param Ready eventOrder orientation z)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Attachments (Signed Side pressure polar twist)
open Mount (Window Index study atCenter)

variable {f : Map} {x : S} {u : U} {n : ℕ} {g : Fin n → Fin 5}
    {l : Fin 4 → Fin n} {k : Fin 4} {b : Mount.Signs} {γ : ℝ → Param} {X : Y}
    (W : Window f x u) (M : AuxiliaryChart g (b ∘ g) l k γ X)
    {L : ℝ} {α : Placement}

theorem Mounted.base (h : Mounted W M L α) (i : J) (p : P) (hp : ‖p‖ ≤ L) :
    W.run 0 n γ b (window L) (α i p) = (mountedChart W M L).toWorld (old M.a L i p) := by
  have he := h.valid.base i p hp
  exact he.symm.trans (congrArg (mountedChart W M L).toWorld
    (solid_base M.signing h.sized.positive i p))

theorem Mounted.signed (h : Mounted W M L α) (e : Exposed W M L) (hf : Imm f)
    (hr : Imm (W.run 0 n γ b (window L))) (hq : Ready (γ (window L))) (i : J) :
    Signed (W.run 0 n γ b (window L)) (mountedKit W M L α) i
      (xor (twist x) (b (orderedLabel M i))) := by
  let q := γ (window L)
  let j := orderedLabel M i
  let y := α i 0
  let Y₀ := old M.a L i 0
  let Z := X + M.ψ (window L,Y₀)
  let G := W.run 0 n γ b (window L)
  let φ := score W M L i
  let K := mountedKit W M L α
  have hL := h.sized.positive
  have h0 : ‖(0 : P)‖ ≤ L := by simpa using hL.le
  have hy : G y = W.world Z := h.base W M i 0 h0
  have hl : W.label y = some j := h.label W M i 0 h0
  have hz : ∀ᶠ p in 𝓝 (0 : P), φ (G (K.foot i p)) = 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_mem
      (gt_mem_nhds (by simpa using hL : ‖(0 : P)‖ < L))] with p hp
    change φ (G (α i p)) = 0
    rw [show G (α i p) = _ from h.base W M i p (le_of_lt hp)]
    exact e.zero W M hL i p (le_of_lt hp)
  have hres : TestSpheres.residual q Z (z j) = 0 := by
    have hh : φ (G y) = 0 := hz.self_of_nhds
    rw [hy] at hh
    change TestSpheres.residual q (W.localPoint (W.world Z)) (z j) = 0 at hh
    rwa [W.local_world] at hh
  have hst : study Z := e.study Y₀ (old_bound M.signing hL i (h0.trans (by linarith)))
  obtain ⟨p,_,hp,hdet⟩ := W.signed_preimage hf (Mount.ready_stage hq 0 n) b hst hy hl
  have hs : Side G (K.foot i) 0 (-(W.radial j Z)) (xor (twist x) (b j)) :=
    radial_side W (i := i) h.valid hr hp hdet
  have hd : DifferentiableAt ℝ φ (G y) := (score_smooth W M L i).differentiable (by simp) _
  have hray : 0 < fderiv ℝ φ (G y) (W.radial j Z) := by
    obtain ⟨m,hm,hm'⟩ := W.ray_exterior (hq.positive j) hres
    have he : G y = W.ray j Z 0 := by simp [Mount.Window.ray,hy]
    have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (W.radial_derivative j Z) he
    rwa [hh.unique hm']
  exact signed_by_ray h.valid hr hd hz (e.incoming W M hL α i) hray hs

theorem Mounted.bits (h : Mounted W M L α) (e : Exposed W M L) (hf : Imm f)
    (hr : Imm (W.run 0 n γ b (window L))) (hq : Ready (γ (window L))) :
    (mountedKit W M L α).bits (W.run 0 n γ b (window L)) =
      fun i => xor (twist x) (b (orderedLabel M i)) :=
  funext fun i => (h.signed W M e hf hr hq i).eq

theorem bubble_label : orderedLabel M 3 = g (l k) := by
  rw [orderedLabel,M.order.last,eventOrder,comp_apply,TestSpheres.reorder_last]

theorem signed_mounted (hf : Imm f) (hg : Index n g) (hl : Injective l)
    (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g (eventOrder l k) γ X)
    (hu : UniqueEvent (W.localMovie n γ b X)) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), ∃ α : Placement, Mounted W M L α ∧
      (∀ i, Signed (W.run 0 n γ b (window L)) (mountedKit W M L α) i
        (xor (twist x) (b (orderedLabel M i)))) ∧
      (mountedKit W M L α).bits (W.run 0 n γ b (window L)) 3 =
        xor (twist x) (b (g (l k))) := by
  have hr := W.regular_run hf hc (fun t => Mount.ready_stage (hp t) 0 n) b
  filter_upwards [mounted W M hf hg hl hc hp hx ho hu,exposed W M hx] with L hm he
  obtain ⟨α,hα⟩ := hm
  exact ⟨α,hα,hα.signed W M he hf (hr.2 _) (hp _),
    by simp only [hα.bits W M he hf (hr.2 _) (hp _),bubble_label M]⟩

end SphereQ.Convert
end
#print axioms SphereQ.Convert.Mounted.signed
#print axioms SphereQ.Convert.signed_mounted
