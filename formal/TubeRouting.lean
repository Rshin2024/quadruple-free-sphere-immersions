import TubeData

/-!
# Uniform separation of the actual moving solids

The charts for the old map use the sphere atlas. At a central axis
point only the differential of the given spatial tube chart is needed.
The uniform statement applies to any subset of the transverse bundle,
without an angular or longitudinal parametrization assumption.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {L : ℝ} {F : Movie} {u : U} {t : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint_rank {f : ℝ → E → Y} (hf : ContDiff ℝ ∞ (uncurry f))
    {p : E} (hi : Injective (fderiv ℝ (f t) p)) :
    ∃ B : (ℝ × E) →L[ℝ] (ℝ × Y), HasStrictFDerivAt (fun z : ℝ × E => (z.1, f z.1 z.2)) B (t,p) ∧ Injective B := by
  have hd := hf.contDiffAt.hasStrictFDerivAt (x:=(t,p)) (by simp)
  have hj := (hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id p)
  have hh := hd.hasFDerivAt.comp p hj
  apply Routing.immersed_differential hd
  change Injective (fderiv ℝ (uncurry f ∘ Prod.mk t) p) at hi
  rw [hh.fderiv] at hi
  exact hi

theorem background_charts (hf : Regular F) :
    Routing.ChartsNear (fun t : Time => F t.val) univ := by
  apply Routing.ChartsNear.of_derivative (V:=ℝ × P) (W:=ℝ × Y)
  intro t x _
  let c := chartAt P x
  let φ := fun z : Time × S => (z.1.val,c z.2)
  let ψ := fun z : Time × Y => (z.1.val,z.2)
  let G := fun z : ℝ × P => (z.1,F z.1 (param x z.2))
  have hsm : ContDiff ℝ ∞ (uncurry (fun t => F t ∘ param x)) := spatial_smooth hf.1 x
  have hI := (hf.chart t.val x).2
  obtain ⟨B,hB,hi⟩ := joint_rank (f:=fun t => F t ∘ param x) hsm hI
  refine ⟨univ ×ˢ c.source,φ,ψ,G,B,isOpen_univ.prod c.open_source,
    ⟨mem_univ _,mem_chart_source _ _⟩,?_,?_,?_,hB,hi⟩
  · exact continuous_fst.subtype_val.continuousOn.prodMk
      (c.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))
  · intro a ha b hb h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (c.injOn ha.2 hb.2 (congrArg Prod.snd h))
  · intro z hz
    exact Prod.ext rfl (congrArg (F z.1.val) (c.left_inv hz.2))

def solidAt {L : ℝ} {d : J → ℝ} (B : Solid) (t : Time) (z : Core L d × P) :=
  B z.1.val.1 t.val (z.1.val.2,z.2)

variable (D : Data F u L)

theorem solid_cont :
    Continuous (fun z : Time × Core L D.stop × P => solidAt D.tube z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := z.2.1.val.1
  have hp : Continuous (fun w : Time × Core L D.stop × P => w.2.1.val.1) :=
    continuous_snd.fst.subtype_val.fst
  have hq : Continuous (fun w : Time × Core L D.stop × P =>
      (w.1.val,w.2.1.val.2,w.2.2)) :=
    continuous_fst.subtype_val.prodMk (continuous_snd.fst.subtype_val.snd.prodMk continuous_snd.snd)
  have h := ((D.smooth i).continuous.comp hq).continuousAt (x:=z)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hp.continuousAt (x:=z)).eventually
    (isOpen_discrete ({i} : Set J) |>.mem_nhds (show z.2.1.val.1 ∈ ({i} : Set J) from rfl))]
    with w hw
  change w.2.1.val.1 = i at hw
  simp only [solidAt,hw,Function.comp_apply,uncurry_apply_pair]

section Chart
local instance : MetricSpace J := TopologicalSpace.metrizableSpaceMetric J

theorem solid_charts :
    Routing.ChartsNear (solidAt (L:=L) (d:=D.stop) D.tube)
      (Routing.sectionAt (Core L D.stop) (0:P)) := by
  apply Routing.ChartsNear.of_derivative (V:=ℝ × Section) (W:=ℝ × Y)
  rintro t _ ⟨c,rfl⟩
  let i := c.val.1
  let W := {z : Time × Core L D.stop × P | z.2.1.val.1 = i}
  let φ := fun z : Time × Core L D.stop × P => (z.1.val,z.2.1.val.2,z.2.2)
  let ψ := fun z : Time × Y => (z.1.val,z.2)
  have ho : IsOpen W :=
    (isOpen_discrete ({i} : Set J)).preimage
      (continuous_snd.fst.subtype_val.fst : Continuous (fun z : Time × Core L D.stop × P =>
        z.2.1.val.1))
  have hc : Continuous φ :=
    continuous_fst.subtype_val.prodMk (continuous_snd.fst.subtype_val.snd.prodMk continuous_snd.snd)
  obtain ⟨B,hB,hi⟩ := joint_rank (D.smooth i)
    (D.rank t.val t.property i c.val.2 c.property)
  refine ⟨W,φ,ψ,(fun z => (z.1,D.tube i z.1 z.2)),B,ho,rfl,hc.continuousOn,?_,?_,hB,hi⟩
  · intro a ha b hb h
    have hu : a.2.1.val.1 = b.2.1.val.1 :=
      (show a.2.1.val.1 = i from ha).trans (show b.2.1.val.1 = i from hb).symm
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨h3,h4⟩ := Prod.mk.inj h2
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext (Prod.ext hu h3)) h4)
  · intro z hz
    change z.2.1.val.1 = i at hz
    simp only [φ,ψ,solidAt,hz]

/-- The axes may self-cross away from the background. Distinct points of
the new patch that project to a nearby station are handled by local
injectivity on all three solid parameters. -/
theorem routing_width (hf : Regular F) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Time, ∀ {A : Type} (p : A → Core L D.stop × P),
      Injective p → (∀ a, ‖(p a).2‖ < r) →
      Routing.Compatible (F t.val) (solidAt D.tube t ∘ p) := by
  let := compact_core L D.stop
  have hb : Continuous (fun p : Time × S => F p.1.val p.2) :=
    hf.1.cont.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  have h := Routing.uniform_tubes (f:=fun t : Time => F t.val) hb (solid_cont D)
    (fun t => D.compatible t.val t.property) (background_charts hf) (solid_charts D)
  obtain ⟨r,hr,hh⟩ := h
  exact ⟨r,hr,fun t _ p hi hw => hh t p hi (fun a => by rw [dist_zero_right]; exact hw a)⟩

end Chart
end SphereQ.Tubes
end
