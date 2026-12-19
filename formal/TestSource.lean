import TestClearance
import TestLoop

/-!
# Parametrized full test spheres

Each complete test sphere is the restriction of a smooth ambient affine
similarity to the same unit sphere. This file makes the distinction
between source points and labels explicit in the ten-crossing count.
-/

noncomputable section
namespace TestSpheres
open scoped ContDiff

abbrev UnitSphere := {q : Pt // sq q = 1}

def similarity (p : Param) (i : Fin 5) (q : Pt) := center (z i) + radius p i • q
def surface (p : Param) (i : Fin 5) (q : UnitSphere) := similarity p i q.val
def fiveMap (p : Param) (a : Fin 5 × UnitSphere) := surface p a.1 a.2
def fourMap (p : Param) (i : Fin 5) (a : Fin 4 × UnitSphere) := surface p (i.succAbove a.1) a.2

def fourDistinct {A : Type} (f : A → Pt) (X : Pt) :=
  ∃ a : Fin 4 → A, Function.Injective a ∧ ∀ k, f (a k) = X

def positive (p : Param) := ∀ i, 0 < radiusSq p (z i)

variable {p : Param} {i : Fin 5} {X : Pt} {r : ℝ}

theorem radius_pos (h : 0 < radiusSq p (z i)) : 0 < radius p i :=
  Real.sqrt_pos.mpr h

theorem similarity_smooth (h : 0 < radiusSq p (z i)) (q : Pt) :
    ContDiffAt ℝ ∞ (fun a : Param × Pt => similarity a.1 i a.2) (p,q) := by
  have hr : ContDiffAt ℝ ∞ (fun a : Param × Pt => radius a.1 i) (p,q) :=
    (Real.contDiffAt_sqrt h.ne').comp (p,q)
      (show ContDiffAt ℝ ∞ (fun a : Param × Pt => radiusSq a.1 (z i)) (p,q) by
        unfold radiusSq; fun_prop)
  unfold similarity
  exact contDiffAt_const.add (hr.smul contDiffAt_snd)

theorem similarity_derivative (p : Param) (i : Fin 5) (q W : Pt) :
    HasDerivAt (fun s : ℝ => similarity p i (q + s • W)) (radius p i • W) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).smul_const W
  rw [one_smul] at h
  exact ((h.const_add q).const_smul (radius p i)).const_add (center (z i))

theorem similarity_regular (h : 0 < radiusSq p (z i)) :
    Function.Injective (fun W : Pt => radius p i • W) :=
  smul_right_injective Pt (radius_pos h).ne'

theorem surface_injective (h : 0 < radiusSq p (z i)) : Function.Injective (surface p i) := by
  intro q w he
  exact Subtype.ext (similarity_regular h (add_left_cancel he))

theorem surface_on (h : 0 < radiusSq p (z i)) (q : UnitSphere) :
    residual p (surface p i q) (z i) = 0 := by
  rw [residual_distance,surface,similarity,add_sub_cancel_left,sq_smul,q.property,radius,
    Real.sq_sqrt h.le,mul_one,sub_self]

theorem surface_iff (h : 0 < radiusSq p (z i)) :
    residual p X (z i) = 0 ↔ ∃ q, surface p i q = X := by
  constructor
  · intro he
    rw [residual_distance,sub_eq_zero] at he
    have hr := (radius_pos h).ne'
    refine ⟨⟨(radius p i)⁻¹ • (X - center (z i)),?_⟩,?_⟩
    · rw [sq_smul,inv_pow,he,radius,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
    · simp only [surface,similarity,smul_inv_smul₀ hr,add_sub_cancel]
  · rintro ⟨q,rfl⟩
    exact surface_on h q

theorem fiber_same_label (h : positive p) {a b : Fin 5 × UnitSphere}
    (he : fiveMap p a = fiveMap p b) (hi : a.1 = b.1) : a = b := by
  obtain ⟨i,q⟩ := a
  obtain ⟨j,w⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Prod.mk i) (surface_injective (h i) he)

/-- Removing an arbitrary one of the five labels gives exactly the
simultaneous residual criterion on the other four. -/
theorem fourMap_iff (h : ∀ k, 0 < radiusSq p (labels i k)) :
    fourDistinct (fourMap p i) X ↔ quadruple (labels i) p X := by
  constructor
  · rintro ⟨a,ha,hx⟩
    have hi : Function.Injective (fun k => (a k).1) := by
      intro k l he
      apply ha
      have e := (hx k).trans (hx l).symm
      unfold fourMap at e
      rw [show (a k).1 = (a l).1 from he] at e
      exact Prod.ext he (surface_injective (h (a l).1) e)
    intro j
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective hi j
    exact (surface_iff (h _)).mpr ⟨(a k).2,hx k⟩
  · intro hx
    choose q hq using fun k => (surface_iff (h k)).mp (hx k)
    exact ⟨fun k => (k,q k),fun _ _ he => congrArg Prod.fst he,hq⟩

theorem complement_four {a : Fin 4 → Fin 5} (ha : Function.Injective a) :
    ∃ i : Fin 5, ∀ k : Fin 4, ∃ l, a l = i.succAbove k := by
  have hns : ¬Function.Surjective a := by
    intro hs
    have he := Fintype.card_le_of_surjective a hs
    simp at he
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨i,hi⟩ := hns
  choose f hf using fun l => Fin.exists_succAbove_eq (hi l)
  have hinj : Function.Injective f := by
    intro k l he
    apply ha
    rw [← hf k,← hf l,he]
  refine ⟨i,fun k => ?_⟩
  obtain ⟨l,rfl⟩ := Finite.surjective_of_injective hinj k
  exact ⟨l,(hf l).symm⟩

/-- Four distinct preimages of a point under the full five-sphere map
are equivalent to an actual simultaneous four-label intersection. -/
theorem fiveMap_iff (h : positive p) :
    fourDistinct (fiveMap p) X ↔ ∃ i, quadruple (labels i) p X := by
  constructor
  · rintro ⟨a,ha,hx⟩
    have hi : Function.Injective (fun k => (a k).1) :=
      fun k l he => ha (fiber_same_label h ((hx k).trans (hx l).symm) he)
    obtain ⟨i,hh⟩ := complement_four hi
    refine ⟨i,fun k => ?_⟩
    obtain ⟨l,hl⟩ := hh k
    change (a l).1 = i.succAbove k at hl
    change residual p X (z (i.succAbove k)) = 0
    rw [← hl]
    exact (surface_iff (h _)).mpr ⟨(a l).2,hx l⟩
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha,hx⟩ := (fourMap_iff (i := i) (fun _ => h _)).mpr hi
    refine ⟨fun k => (i.succAbove (a k).1,(a k).2),?_,hx⟩
    intro k l he
    obtain ⟨hf,hs⟩ := Prod.mk.inj he
    exact ha (Prod.ext (Fin.succAbove_right_injective hf) hs)

theorem loop_positive (hr : 0 < r) (hs : r ≤ 1/100000) (t : ℝ) : positive (loop r t) := by
  obtain ⟨ha,hb,_⟩ := loop_range hr t
  exact radius_positive (by linarith) (by linarith)

theorem fiveMap_event (hr : 0 < r) (hs : r ≤ 1/100000) (t : ℝ) (X : Pt) :
    fourDistinct (fiveMap (loop r t)) X ↔
      ∃ i s, t = eventTime r s i ∧ X = crossingPt r s i := by
  rw [fiveMap_iff (loop_positive hr hs t)]
  exact exists_congr fun i => loop_quadruple hr hs i t X

theorem source_exactly_ten (hr : 0 < r) (hs : r ≤ 1/100000) :
    {t | ∃ X, fourDistinct (fiveMap (loop r t)) X}.ncard = 10 := by
  have he : {t | ∃ X, fourDistinct (fiveMap (loop r t)) X} = eventSet r := by
    ext t
    simp only [eventSet,Set.mem_ofPred_eq,fiveMap_iff (loop_positive hr hs t)]
    exact exists_comm
  rw [he]
  exact exactly_ten hr hs

theorem event_fiber (hr : 0 < r) (hs : r ≤ 1/100000) (s : Bool) (i : Fin 5) :
    {a | fiveMap (crossing r s i) a = crossingPt r s i}.ncard = 4 := by
  have hp : positive (crossing r s i) := loop_crossing hr hs s i ▸ loop_positive hr hs (eventTime r s i)
  let S := {a | fiveMap (crossing r s i) a = crossingPt r s i}
  have hinj : Set.InjOn Prod.fst S :=
    fun _ ha _ hb => fiber_same_label hp (ha.trans hb.symm)
  have he : Prod.fst '' S = Set.range i.succAbove := by
    ext j
    constructor
    · rintro ⟨⟨l,q⟩,hq,rfl⟩
      refine Fin.exists_succAbove_eq ?_
      change l ≠ i
      intro hl
      subst l
      exact fifth_ne hr s i ((surface_iff (hp i)).mpr ⟨q,hq⟩)
    · rintro ⟨k,rfl⟩
      have h := (crossing_quadruple r s i _).mpr rfl k
      obtain ⟨q,hq⟩ := (surface_iff (hp _)).mp h
      exact ⟨(i.succAbove k,q),hq,rfl⟩
  rw [← hinj.ncard_image,he,
    Set.ncard_range_of_injective Fin.succAbove_right_injective,Nat.card_fin]

theorem fourMap_event (u : ℝ) (hu : |u| ≤ 1) (X : Pt) :
    fourDistinct (fourMap (u,0) 4) X ↔ X = 0 ∧ u = 0 := by
  rw [fourMap_iff (i := 4) (fun _ => radius_positive (p := (u,0)) hu (by norm_num) _),
    quadruple_iff (labels_strict _).injective]
  simp [disc]

end TestSpheres
