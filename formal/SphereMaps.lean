import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parametrized immersions of the actual unit two-sphere

Coordinates in the range are the three real coordinates used in the
local calculation. The source carries Mathlib's smooth sphere atlas.
The derivative has domain the two-dimensional tangent space.
-/
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace SphereQ

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev S := ↥(sphere (0 : V) 1)
abbrev Y := ℝ × ℝ × ℝ
abbrev Map := S → Y
abbrev Movie := ℝ → Map
abbrev U := Set Y

def Imm (f : Map) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ f ∧ ∀ x, Injective (mvfderiv (𝓡 2) f x)

def Coincidence (f : Map) (p : Fin 4 → S) (y : Y) : Prop :=
  Injective p ∧ ∀ i, f (p i) = y

def Free (f : Map) : Prop := ∀ y p, ¬ Coincidence f p y

structure Good (u : U) (f : Map) : Prop where
  imm : Imm f
  free : Free f
  inside : ∀ x, f x ∈ u

abbrev Objects (u : U) := { f : Map // Good u f }

def Smooth (F : Movie) : Prop :=
  ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,Y) ∞ (uncurry F)

def Regular (F : Movie) : Prop := Smooth F ∧ ∀ t, Imm (F t)

structure Allowed (u : U) (F : Movie) : Prop where
  smooth : Smooth F
  good : ∀ t, Good u (F t)

def Joined (u : U) (f g : Map) : Prop :=
  ∃ F, Allowed u F ∧ F 0 = f ∧ F 1 = g

variable {f g h : Map} {F G : Movie} {t : ℝ} {u v : U} {x : S}

theorem sphere_smooth_at (f : Map) (x : S) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Y) ∞ f x ↔
    ContDiffAt ℝ ∞ (f ∘ (chartAt P x).symm) (chartAt P x x) := by
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt]
  have h : range (𝓡 2) = (univ : Set P) := range_id
  rw [h,contDiffWithinAt_univ]
  rfl

theorem smooth_at (F : Movie) (t : ℝ) (x : S) :
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,Y) ∞ (uncurry F) (t,x) ↔
    ContDiffAt ℝ ∞ (fun z : ℝ × P => F z.1 ((chartAt P x).symm z.2)) (t, chartAt P x x) := by
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt]
  have h : range ((𝓘(ℝ,ℝ)).prod (𝓡 2)) = (univ : Set (ℝ × P)) := range_id
  rw [h,contDiffWithinAt_univ]
  rfl

theorem inj_iff {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : S → Z) (x : S) (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,Z) ∞ f x) :
    Injective (mvfderiv (𝓡 2) f x) ↔
    Injective (fderiv ℝ (f ∘ (chartAt P x).symm) (chartAt P x x)) := by
  rw [(hf.mdifferentiableAt (by simp)).mvfderiv]
  have h : range (𝓡 2) = (univ : Set P) := range_id
  rw [h,fderivWithin_univ]
  rfl

theorem Smooth.slice (h : Smooth F) (t : ℝ) : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ (F t) :=
  ContMDiff.comp (f := fun x => (t,x)) h (contMDiff_const.prodMk contMDiff_id)

theorem Smooth.cont (h : Smooth F) : Continuous (uncurry F) := ContMDiff.continuous h

theorem Smooth.retime (h : Smooth F) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Smooth (fun t => F (φ t)) :=
  ContMDiff.comp (f := fun z : ℝ × S => (φ z.1,z.2)) h
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem Regular.chart (h : Regular F) (t : ℝ) (x : S) :
    ContDiffAt ℝ ∞ (fun z : ℝ × P => F z.1 ((chartAt P x).symm z.2)) (t,chartAt P x x) ∧
    Injective (fderiv ℝ (F t ∘ (chartAt P x).symm) (chartAt P x x)) :=
  ⟨(smooth_at F t x).mp (h.1 (t,x)), (inj_iff _ x ((h.2 t).1 x)).mp ((h.2 t).2 x)⟩

theorem regular_of_charts (hc : ∀ t x,
    ContDiffAt ℝ ∞ (fun z : ℝ × P => F z.1 ((chartAt P x).symm z.2)) (t,chartAt P x x) ∧
    Injective (fderiv ℝ (F t ∘ (chartAt P x).symm) (chartAt P x x))) :
    Regular F := by
  have hs : Smooth F := by
    rintro ⟨t,x⟩
    exact (smooth_at _ t x).mpr (hc t x).1
  exact ⟨hs, fun t => ⟨hs.slice t, fun x => (inj_iff _ x (hs.slice t x)).mpr (hc t x).2⟩⟩

theorem Allowed.regular (h : Allowed u F) : Regular F := ⟨h.smooth, fun t => (h.good t).imm⟩

theorem Good.mono (hf : Good u f) (hu : u ⊆ v) : Good v f :=
  ⟨hf.imm,hf.free,fun x => hu (hf.inside x)⟩

theorem free_of_injective (h : Injective f) : Free f := by
  rintro y p ⟨hi,he⟩
  exact (show (0 : Fin 4) ≠ 1 by decide) (hi (h ((he 0).trans (he 1).symm)))

/-- An affine coordinate identification of Euclidean three-space with the
three real coordinates used throughout the four-sheet model. -/
def coordinates : V →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x 0, x 1, x 2)
    map_add' := by intros; simp
    map_smul' := by intros; simp }

def vector : Y →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 ![x.1,x.2.1,x.2.2]
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro r x; ext i; fin_cases i <;> rfl }

@[simp] lemma vec_coord (x : V) : vector (coordinates x) = x := by
  ext i
  fin_cases i <;> rfl

@[simp] lemma coord_vec (x : Y) : coordinates (vector x) = x := rfl

theorem coords_inj : Injective coordinates := LeftInverse.injective vec_coord
theorem vec_inj : Injective vector := LeftInverse.injective coord_vec

def outward : Map := fun x => coordinates x.val
def inward : Map := -outward

theorem stereo_deriv {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : S → Z} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,Z) ∞ f) (x : S) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt P x).symm) (chartAt P x x) := by
  have h := contMDiffAt_iff_source.mp (hf x)
  rw [contMDiffWithinAt_iff_contDiffWithinAt,
    show range (𝓡 2) = (univ : Set P) from range_id,contDiffWithinAt_univ] at h
  exact h

theorem outward_inj : Injective outward := coords_inj.comp Subtype.val_injective

theorem inward_inj : Injective inward :=
  fun _ _ h => outward_inj (neg_injective h)

theorem outward_regular : Imm outward := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ (Subtype.val : S → V) := contMDiff_coe_sphere
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ outward := coordinates.contMDiff.comp hv
  refine ⟨hc, fun x => (inj_iff _ x (hc x)).mpr ?_⟩
  have hi := (inj_iff _ x (hv x)).mp (injective_mvfderiv_subtypeVal_sphere x)
  have hd := (stereo_deriv hv x).differentiableAt (by simp)
  change Injective (fderiv ℝ (⇑coordinates ∘ Subtype.val ∘ (chartAt P x).symm) _)
  rw [fderiv_comp _ coordinates.differentiableAt hd,coordinates.fderiv]
  exact coords_inj.comp hi

theorem inward_regular : Imm inward := by
  refine ⟨outward_regular.1.neg, fun x => ?_⟩
  rw [inward,mvfderiv_neg]
  exact neg_injective.comp (outward_regular.2 x)

def e : Objects univ :=
  ⟨outward,outward_regular,free_of_injective outward_inj,fun _ => mem_univ _⟩
def ne : Objects univ :=
  ⟨inward,inward_regular,free_of_injective inward_inj,fun _ => mem_univ _⟩

theorem round_distinct : e ≠ ne := by
  intro h
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (E:=V) |>.mpr zero_le_one).to_subtype
  have heq : outward x = -(outward x) := congrFun (congrArg Subtype.val h) x
  have hz : outward x = 0 := by
    have hi : (2:ℝ) • (outward x) = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact heq
    exact (smul_eq_zero.mp hi).resolve_left (by norm_num)
  exact ne_zero_of_mem_unit_sphere x (coords_inj (hz.trans (map_zero coordinates).symm))

theorem Joined.refl (hf : Good u f) : Joined u f f :=
  ⟨fun _ => f, ⟨hf.imm.1.comp contMDiff_snd, fun _ => hf⟩, rfl, rfl⟩

theorem Joined.symm (h : Joined u f g) : Joined u g f := by
  obtain ⟨F,hF,rfl,rfl⟩ := h
  exact ⟨fun t => F (1-t), ⟨hF.smooth.retime (contDiff_const.sub contDiff_id),
    fun _ => hF.good _⟩,by simp,by simp⟩

theorem Joined.mono (h : Joined u f g) (hu : u ⊆ v) : Joined v f g := by
  obtain ⟨F,hF,h0,h1⟩ := h
  exact ⟨F,⟨hF.smooth,fun t => (hF.good t).mono hu⟩,h0,h1⟩

theorem Joined.of_times (h : Allowed u F) (s t : ℝ) : Joined u (F s) (F t) := by
  let φ : ℝ → ℝ := fun x => (1-x)*s+x*t
  have hd : ContDiff ℝ ∞ φ := ((contDiff_const.sub contDiff_id).mul contDiff_const).add
    (contDiff_id.mul contDiff_const)
  exact ⟨fun x => F (φ x),⟨h.smooth.retime hd,fun _ => h.good _⟩,
    by simp [φ], by simp [φ]⟩

def joinMovie (F G : Movie) (t : ℝ) :=
  if t ≤ 1/2 then F (Real.smoothTransition (3*t))
  else G (Real.smoothTransition (3*t-2))

theorem joinMovie_left (he : F 1 = G 0) (ht : t < 2/3) :
    joinMovie F G t = F (Real.smoothTransition (3*t)) := by
  unfold joinMovie
  split
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3*t-2 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*t),he]

theorem Allowed.join (hF : Allowed u F) (hG : Allowed u G) (he : F 1 = G 0) :
    Allowed u (joinMovie F G) := by
  constructor
  · rintro ⟨t,x⟩
    rcases lt_or_ge t (2/3) with ht | ht
    · have hs := hF.smooth.retime (φ := fun r => Real.smoothTransition (3*r))
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (gt_mem_nhds ht)] with z hz
      change joinMovie F G z.1 z.2 = _
      rw [joinMovie_left he hz]
      rfl
    · have hs := hG.smooth.retime (φ := fun r => Real.smoothTransition (3*r-2))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
          contDiff_const))
      apply (hs (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
        (lt_mem_nhds (by linarith : 1/2 < t))] with z hz
      change joinMovie F G z.1 z.2 = _
      rw [joinMovie, if_neg (not_le.mpr hz)]
      rfl
  · intro t
    unfold joinMovie
    split
    · exact hF.good _
    · exact hG.good _

theorem Joined.trans (h1 : Joined u f g) (h2 : Joined u g h) : Joined u f h := by
  obtain ⟨F,hF,h0,h1⟩ := h1
  obtain ⟨G,hG,g0,g1⟩ := h2
  refine ⟨joinMovie F G,hF.join hG (h1.trans g0.symm),?_,?_⟩
  · simpa [joinMovie] using h0
  · norm_num [joinMovie]
    exact g1

def same (u : U) : Setoid (Objects u) where
  r f g := Joined u f.val g.val
  iseqv := ⟨fun f => Joined.refl f.property,fun h => Joined.symm h,fun p q => Joined.trans p q⟩

abbrev Classes (u : U) := Quotient (same u)

def cls {u : U} (f : Objects u) : Classes u := Quotient.mk (same u) f

theorem classes_eq {f g : Objects u} : cls f = cls g ↔ Joined u f.val g.val :=
  ⟨fun q => Quotient.exact q,fun h => Quotient.sound (s := same u) h⟩

def enlarge (h : u ⊆ v) (f : Objects u) : Objects v := ⟨f.val,f.property.mono h⟩

def forget (h : u ⊆ v) : Classes u → Classes v :=
  Quotient.lift (fun f => cls (enlarge h f)) (fun _ _ q => Quotient.sound (Joined.mono q h))

@[simp] theorem forget_cls (h : u ⊆ v) (f : Objects u) :
    forget h (cls f) = cls (enlarge h f) := rfl

/-- The two-class assertion expressed in terms of genuine regular
homotopies of the sphere, without a combinatorial model of the source. -/
def TwoClasses : Prop :=
  (¬ Joined univ outward inward) ∧
    ∀ f : Map, Good univ f → Joined univ f outward ∨ Joined univ f inward

end SphereQ
end
#print axioms SphereQ.outward_regular
#print axioms SphereQ.inward_regular
#print axioms SphereQ.Joined.trans
#print axioms SphereQ.regular_of_charts
#print axioms SphereQ.classes_eq
