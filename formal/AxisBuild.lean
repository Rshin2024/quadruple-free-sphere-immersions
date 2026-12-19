import AxisSeed

/-! # Thickening the four good axes and fixing the original end maps -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet Solid)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

variable {u : U} {f g : Map} {K N : Kit} {F G : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A D : Curves} {v : Velocities} {i : J}

def seedCurves (a : Feet) (F : Movie) (Q : ℝ → Ambient) (v : Velocities)
    (K N : Kit) := fill (direct a F Q v) K N

structure Built (u : U) (f : Map) (K : Kit) (g : Map) (N : Kit)
    (G : Movie) (Q : ℝ → Ambient) (a : Feet) (r : ℝ) (D : Curves) (B : Solid) : Prop where
  allowed : Allowed u G
  left : G 0 = f
  right : G 1 = g
  room : ∀ t ∈ I, origin Q t ∈ u
  misses : ∀ t ∈ I, ∀ x, G t x ≠ origin Q t
  different : ∀ i t, t ∈ I → ∀ q ∈ Ioc (0:ℝ) 1, D i t q ≠ origin Q t
  inside : ∀ i t, t ∈ I → ∀ q ∈ I, D i t q ∈ u
  consistent : ∀ t ∈ I, Route.Compatible G D t
  solid : ∀ i, ∃ δ > (0:ℝ), Sleeves.Output (D i) (body a G i)
    (K.tube i) (N.tube i) Q (direction i) r δ (B i)

theorem Setup.inputs (h : Setup u f K g N F Q a r) (hv : Approach F K N a v)
    (hb : 0 < b) (hc : ∀ i t q, |q| ≤ b → seedCurves a F Q v K N i t q = ray Q i t q)
    (he : ∀ i, Straight (Q 0) (direction i) b (K.tube i) ∧
      Straight (Q 1) (direction i) b (N.tube i))
    (H : Route.Result u F G (seedCurves a F Q v K N) D (Attachments.sites a) b (origin Q))
    (hr : ∀ t ∈ I, ∀ i, Injective (Sleeves.columns (v i t) (fderiv ℝ (G t ∘ a i t) 0)))
    (i : J) : Sleeves.Input (D i) (body a G i) (K.tube i) (N.tube i)
      Q (direction i) b r := by
  refine ⟨hb,h.feet.positive,direction_unit i,H.arcs i,
    h.feet.target_smooth H.background i,h.rooms.world,h.rooms.local_map,
    fun _ ht _ hq => H.moving _ _ ht _ hq,?_,fun t _ => (H.matchFoot i t).symm,
    ?_,?_,?_⟩
  · intro t _ q hq
    rw [H.initial _ _ _ ((le_abs_self q).trans hq),hc i t q hq]
    rfl
  · intro t ht
    rw [Sleeves.velocity,H.final,seedCurves,h.fill_deriv hv]
    exact hr t ht i
  · refine ⟨h.initial.smooth i,?_,?_,fun q hq => h.initial.rank i q
      (by rw [h.start_stop];exact hq),(he i).1⟩
    · intro q _
      rw [H.axes_fixed _ (by simp),seedCurves,fill_left]
    intro p hp
    rw [body,H.background_fixed _ (by simp),h.rooms.left,h.feet.start i _ hp]
    exact (congrArg (fun q => K.tube i (q,p)) (h.start_stop i).symm).trans
      (h.initial.base i p (hp.trans (h.feet.rim i).1.le))
  · refine ⟨h.terminal.smooth i,?_,?_,fun q hq => h.terminal.rank i q
      (by rw [h.end_stop];exact hq),(he i).2⟩
    · intro q _
      rw [H.axes_fixed _ (by simp),seedCurves,fill_right]
    intro p hp
    rw [body,H.background_fixed _ (by simp),h.rooms.right,h.feet.finish i _ hp]
    exact (congrArg (fun q => N.tube i (q,p)) (h.end_stop i).symm).trans
      (h.terminal.base i p (hp.trans (h.feet.rim i).2.le))

theorem Setup.build {z : Y} (h : Setup {z}ᶜ f K g N F Q a r) (hv : Approach F K N a v) :
    ∃ G D B, Built {z}ᶜ f K g N G Q a r D B := by
  obtain ⟨b,hs,hc,he⟩ := h.seed hv (isClosed_singleton.isOpen_compl)
  obtain ⟨X,hr,H⟩ := Route.route hs z (fun _ h => h) hv.stable
  have h₀ := H.background_fixed 0 (by simp)
  have h₁ := H.background_fixed 1 (by simp)
  have hy := h.inputs hv hs.positive hc he H hr
  choose B δ hδ _hδ hB using fun i => (hy i).build
  refine ⟨_,_,B,H.allowed,h₀.trans h.rooms.left,h₁.trans h.rooms.right,h.rooms.inside,
    ?_,H.separate,H.placed,H.compatible,fun i => ⟨δ i,hδ i,hB i⟩⟩
  intro t ht x
  have hstart := H.initial 0 t 0 hs.positive.le
  rw [← hs.start 0 t ht,← hstart]
  exact H.clear t ht 0 0 ⟨le_rfl,hs.positive.le⟩ x

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Setup.build
