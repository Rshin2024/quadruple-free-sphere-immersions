import EversionTraceControl
import AccessJet
import ParitySmooth

/-!
# Ordered double points of a movie

Keep ambient coordinates for the two source points. Two scalar
equations constrain them to the unit sphere. The other equations
impose equality of the image positions. Two successive height
conditions on the source chord will cut this double surface first to
a curve and then to the reflection pairs.
-/
noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SphereQ.Trace

abbrev E := ℝ × V × V
abbrev R := ℝ × ℝ
abbrev Z := R × V
abbrev World := ℝ × V
abbrev Raw := World → V
abbrev ArcEq := Z × ℝ
abbrev RefEq := ArcEq × ℝ
abbrev Three := E × V
abbrev TripleEq := ArcEq × ℝ × V
abbrev I := Ioo (0:ℝ) 1

def left : E →L[ℝ] World :=
  (ContinuousLinearMap.fst ℝ ℝ (V × V)).prod
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ (V × V)))

def right : E →L[ℝ] World :=
  (ContinuousLinearMap.fst ℝ ℝ (V × V)).prod
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ ℝ (V × V)))

def chord : E →L[ℝ] V :=
  ((ContinuousLinearMap.fst ℝ V V) - (ContinuousLinearMap.snd ℝ V V)).comp
    (ContinuousLinearMap.snd ℝ ℝ (V × V))

def component (i : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj i

def h := (component 0).comp chord
def k := (component 1).comp chord
def l := (component 2).comp chord

def ν (x : V) := ‖x‖ ^ 2 - 1
def norms (a : E) : R := (ν a.2.1,ν a.2.2)
def delta (f : Raw) (a : E) := f (left a) - f (right a)
def surfaceEq (f : Raw) (a : E) : Z := (norms a,delta f a)
def curveEq (f : Raw) (a : E) : ArcEq := (surfaceEq f a,h a)
def reflectionEq (f : Raw) (a : E) : RefEq := (curveEq f a,k a)
def third (b : Three) : World := (b.1.1,b.2)
def tripleEq (f : Raw) (b : Three) : TripleEq :=
  (curveEq f b.1,ν b.2,f (left b.1)-f (third b))

def space : Set E :=
  {a | a.1 ∈ I ∧ a.2.1 ≠ 0 ∧ a.2.2 ≠ 0 ∧ a.2.1 ≠ a.2.2}

def space₃ : Set Three :=
  {b | b.1 ∈ space ∧ b.2 ≠ 0 ∧ b.2 ≠ b.1.2.1 ∧ b.2 ≠ b.1.2.2}

def surface (f : Raw) := {a | a ∈ space ∧ surfaceEq f a = 0}
def curve (f : Raw) := {a | a ∈ surface f ∧ h a = 0}
def reflections (f : Raw) := {a | a ∈ curve f ∧ k a = 0}
def triples (f : Raw) := {b | b ∈ space₃ ∧ tripleEq f b = 0}

def movie (f : Raw) : Movie := fun t x => coordinates (f (t,unit x))

def AmbientSmooth (f : Raw) : Prop := ∀ w, w.2 ≠ 0 → ContDiffAt ℝ ∞ f w

structure Generic (f : Raw) : Prop where
  smooth : AmbientSmooth f
  valid : Allowed univ (movie f)
  start : ∀ x : S, f (0,unit x) = unit x
  finish : ∀ x : S, f (1,unit x) = -unit x
  pairs : ∀ a ∈ surface f, Surjective (fderiv ℝ (surfaceEq f) a)
  cut : ∀ a ∈ curve f, Surjective (fderiv ℝ (curveEq f) a)
  reflected : ∀ a ∈ reflections f, Injective (fderiv ℝ (reflectionEq f) a)
  triple : ∀ b ∈ triples f, Injective (fderiv ℝ (tripleEq f) b)

theorem space_open : IsOpen space :=
  (isOpen_Ioo.preimage continuous_fst).inter <| (isOpen_ne_fun continuous_snd.fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd.snd continuous_const).inter
      (isOpen_ne_fun continuous_snd.fst continuous_snd.snd))

theorem space₃_open : IsOpen space₃ :=
  (space_open.preimage continuous_fst).inter <|
    (isOpen_ne_fun continuous_snd continuous_const).inter <|
    (isOpen_ne_fun continuous_snd continuous_fst.snd.fst).inter
      (isOpen_ne_fun continuous_snd continuous_fst.snd.snd)

theorem ν_smooth : ContDiff ℝ ∞ ν := (contDiff_id.norm_sq ℝ).sub contDiff_const

theorem ν_zero {x : V} : ν x = 0 ↔ ‖x‖ = 1 := by
  unfold ν
  constructor
  · intro h; nlinarith [norm_nonneg x]
  · intro h; simp [h]

theorem ν_unit (x : S) : ν (unit x) = 0 := ν_zero.mpr (unit_length _)

theorem ν_radial {x : V} (hx : ν x = 0) : unit (radial x) = x := by
  have hn := ν_zero.mp hx
  have hz : x ≠ 0 := by intro h; simp [h] at hn
  rw [radial_val hz,hn,inv_one,one_smul]

theorem norms_smooth : ContDiff ℝ ∞ norms :=
  (ν_smooth.comp contDiff_snd.fst).prodMk (ν_smooth.comp contDiff_snd.snd)

theorem surface_smooth {f : Raw} (hf : AmbientSmooth f) {a : E} (ha : a ∈ space) :
    ContDiffAt ℝ ∞ (surfaceEq f) a :=
  norms_smooth.contDiffAt.prodMk (((hf (left a) ha.2.1).comp a left.contDiff.contDiffAt).sub
    ((hf (right a) ha.2.2.1).comp a right.contDiff.contDiffAt))

theorem curve_smooth {f : Raw} (hf : AmbientSmooth f) {a : E} (ha : a ∈ space) :
    ContDiffAt ℝ ∞ (curveEq f) a :=
  (surface_smooth hf ha).prodMk h.contDiff.contDiffAt

theorem reflection_smooth {f : Raw} (hf : AmbientSmooth f) {a : E} (ha : a ∈ space) :
    ContDiffAt ℝ ∞ (reflectionEq f) a :=
  (curve_smooth hf ha).prodMk k.contDiff.contDiffAt

theorem third_smooth : ContDiff ℝ ∞ third := contDiff_fst.fst.prodMk contDiff_snd

theorem triple_smooth {f : Raw} (hf : AmbientSmooth f) {b : Three} (hb : b ∈ space₃) :
    ContDiffAt ℝ ∞ (tripleEq f) b :=
  ((curve_smooth hf hb.1).comp b (f:=Prod.fst) contDiffAt_fst).prodMk
    ((ν_smooth.comp contDiff_snd).contDiffAt.prodMk
      (((hf (left b.1) hb.1.2.1).comp b (f:=fun c : Three => left c.1)
        (left.contDiff.comp contDiff_fst).contDiffAt).sub
        ((hf (third b) hb.2.1).comp b (f:=third) third_smooth.contDiffAt)))

theorem surface_dims : finrank ℝ E = finrank ℝ Z + 2 := by
  simp [E,Z,R,V,finrank_prod]

theorem reflection_dims : finrank ℝ E = finrank ℝ RefEq := by
  simp [RefEq,E,ArcEq,Z,R,V,finrank_prod]

theorem triple_dims : finrank ℝ Three = finrank ℝ TripleEq := by
  simp [Three,TripleEq,E,ArcEq,Z,R,V,finrank_prod]

end SphereQ.Trace
end
#print axioms SphereQ.Trace.triple_smooth
