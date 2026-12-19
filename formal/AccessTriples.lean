import AccessPairs

/-!
# Transverse triple values of one sphere

In dimension nine the triple incidence equations are square. Their
regularity gives local isolation. Compactness of ordered triples follows
from local injectivity of the immersion even along partial diagonals.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

abbrev TripleData := (Fin 3 → P) × Y
abbrev TripleValues := Fin 3 → Y

theorem triple_dim : Module.finrank ℝ TripleData = Module.finrank ℝ TripleValues := by
  simp [TripleData,TripleValues,P,Y,Module.finrank_prod,Module.finrank_pi_fintype]

def tripleTest (f : Map) (c : Fin 3 → S) (z : TripleData) : TripleValues :=
  fun i => f (param (c i) (z.1 i)) - z.2

def tripleFamily (f : Map) (c : Fin 3 → S) (w : TripleData × Coeff) :=
  tripleTest (adjust f w.2) c w.1

def Triples (f : Map) : Prop :=
  ∀ (p : Fin 3 → S) (y : Y), Injective p → (∀ i, f (p i) = y) →
    ∃ c : Fin 3 → S, (∀ i, p i ∈ (chartAt P (c i)).source) ∧
      Injective (fderiv ℝ (tripleTest f c) (coords c p,y))

variable {f : Map}

theorem triple_smooth (hf : Imm f) (c : Fin 3 → S) :
    ContDiff ℝ ∞ (tripleFamily f c) := by
  apply contDiff_pi.mpr
  intro i
  exact ((adjust_joint hf (c i)).comp
    (contDiff_snd.prodMk ((contDiff_apply ℝ P i).comp contDiff_fst.fst))).sub contDiff_fst.snd

theorem triple_onto (hf : Imm f) (c : Fin 3 → S) (B : Coeff) {z : TripleData}
    (hi : Injective (fun i => param (c i) (z.1 i))) :
    Surjective (fderiv ℝ (tripleFamily f c) (z,B)) := by
  apply affine_onto (triple_smooth hf c)
  intro v
  obtain ⟨D,hD⟩ := interpolation (by decide) hi v
  refine ⟨D,fun r => ?_⟩
  funext i
  change adjust f (B+r • D) (param (c i) (z.1 i)) - z.2 =
    (adjust f B (param (c i) (z.1 i)) - z.2) + r • v i
  rw [adjust_value,show D (values (c i) (z.1 i)) = v i from hD i]
  abel

theorem triples_ae (hf : Imm f) :
    ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), Triples (adjust f B) := by
  have h : ∀ᵐ B ∂(Measure.addHaar : Measure Coeff), ∀ b : Fin 3 → Bool, ∀ z,
      tripleFamily f (origin ∘ b) (z,B) = 0 →
      Surjective (fderiv ℝ (tripleFamily f (origin ∘ b)) (z,B)) →
      Injective (fderiv ℝ (tripleTest (adjust f B) (origin ∘ b)) z) :=
    ae_all_iff.mpr fun _ => regular_values (triple_smooth hf _) triple_dim
  filter_upwards [h] with B hb
  intro p y hi he
  choose b hc using fun i => atlas (p i)
  let c := origin ∘ b
  have hp (i : Fin 3) : param (c i) (coords c p i) = p i := (chartAt P _).left_inv (hc i)
  refine ⟨c,hc,hb b _ ?_ (triple_onto hf c B ?_)⟩
  · funext i
    change adjust f B (param (c i) (coords c p i)) - y = 0
    rw [hp,he,sub_self]
  · change Injective (fun i => param (c i) (coords c p i))
    simpa only [hp] using hi

def ordered (f : Map) : Set (Fin 3 → S) :=
  {p | Injective p ∧ ∀ i, f (p i) = f (p 0)}

def tripleValues (f : Map) := {Y | MarkedRound.ThreeAt f Y}

theorem ordered_closed (hf : Imm f) : IsClosed (ordered f) := by
  have hc (i : Fin 3) : Continuous (fun p : Fin 3 → S => f (p i)) :=
    hf.1.continuous.comp (continuous_apply i)
  apply isClosed_iff_frequently.mpr
  intro p hp
  refine ⟨?_,?_⟩
  · intro i j he
    let B : Surface := ⟨f,hf.1⟩
    have hB : FirstOrder (fun _ : Unit => B) := firstOrder_of_continuous continuous_const
    obtain ⟨U,hU,hu⟩ := hB.patch (t := ()) hf (p i)
    have hj : U ∈ 𝓝 (p j) := he ▸ hU
    have h₁ := ((continuous_apply i).tendsto p).eventually (eventually_mem_set.mpr hU)
    have h₂ := ((continuous_apply j).tendsto p).eventually (eventually_mem_set.mpr hj)
    obtain ⟨q,hq,hi,hj'⟩ := (hp.and_eventually (h₁.and h₂)).exists
    have hlocal : InjOn f U := hu.self_of_nhds
    exact hq.1 (hlocal hi hj' ((hq.2 i).trans (hq.2 j).symm))
  · intro i
    exact isClosed_iff_frequently.mp (isClosed_eq (hc i) (hc 0)) p (hp.mono fun _ h => h.2 i)

theorem Triples.ordered_finite (h : Triples f) (hf : Imm f) : (ordered f).Finite := by
  apply (ordered_closed hf).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨c,hc,hi⟩ := h p _ hp.1 hp.2
  let encode := fun q : Fin 3 → S => (coords c q,f (q 0))
  have hs : ContDiff ℝ ∞ (tripleTest f c) := by
    apply contDiff_pi.mpr
    intro i
    exact ((smooth_patch hf (c i)).comp ((contDiff_apply ℝ P i).comp contDiff_fst)).sub
      contDiff_snd
  have henc : ContinuousAt encode p := by
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun i => ?_)
      (hf.1.continuous.comp (continuous_apply 0)).continuousAt
    exact ((chartAt P (c i)).continuousAt (hc i)).comp (f := fun q : Fin 3 → S => q i)
      (continuous_apply i).continuousAt
  have hs' : ContDiffAt ℝ ∞ (tripleTest f c) (encode p) := hs.contDiffAt
  obtain ⟨A,ha⟩ := ChartMovie.Crossing.derivative_equiv hs' hi triple_dim
  let e := hs'.toOpenPartialHomeomorph _ ha (by simp)
  have he : encode p ∈ e.source := hs'.mem_toOpenPartialHomeomorph_source ha (by simp)
  have zero (q : Fin 3 → S) (hq : q ∈ ordered f)
      (hm : ∀ i, q i ∈ (chartAt P (c i)).source) : tripleTest f c (encode q) = 0 := by
    funext i
    change f ((chartAt P (c i)).symm (chartAt P (c i) (q i))) - f (q 0) = 0
    rw [(chartAt P (c i)).left_inv (hm i),hq.2 i,sub_self]
  have hm : ∀ᶠ q in 𝓝 p, ∀ i, q i ∈ (chartAt P (c i)).source :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto p).eventually
      ((chartAt P (c i)).open_source.eventually_mem (hc i))
  have hloc : ∀ᶠ q in 𝓝 p, q ∈ ordered f → q = p := by
    filter_upwards [hm,henc.eventually_mem (e.open_source.mem_nhds he)] with q hq hq'
    intro hroot
    have heq : encode q = encode p := e.injOn hq' he
      ((zero q hroot hq).trans (zero p hp hc).symm)
    funext i
    exact (chartAt P (c i)).injOn (hq i) (hc i)
      (congrArg (fun z : TripleData => z.1 i) heq)
  obtain ⟨U,hU,ho,hp'⟩ := _root_.mem_nhds_iff.mp hloc
  refine ⟨U,ho,Set.ext fun q => ?_⟩
  constructor
  · exact fun hq => hU hq.1 hq.2
  · rintro rfl
    exact ⟨hp',hp⟩

theorem Triples.finite (h : Triples f) (hf : Imm f) : (tripleValues f).Finite := by
  apply ((h.ordered_finite hf).image (fun p => f (p 0))).subset
  rintro y ⟨p,hi,he⟩
  exact ⟨p,⟨hi,fun i => (he i).trans (he 0).symm⟩,he 0⟩

end SphereQ.Access
end
#print axioms SphereQ.Access.triples_ae
#print axioms SphereQ.Access.Triples.finite
