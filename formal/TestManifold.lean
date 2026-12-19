import TestAccess
import SphereMaps

/-!
# The test maps in the smooth atlas of the unit sphere

Each label has its own independently oriented copy of SphereQ.S. The
equivalences below transfer the exact coincidence and multiplicity
calculations from Euclidean coordinates to those parametrizations.
-/

noncomputable section
namespace TestSpheres
open SphereQ
open scoped ContDiff Manifold

theorem coordinates_sq (x : V) : sq (coordinates x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem coordinates_unit (x : S) : sq (outward x) = 1 := by
  have h := Metric.mem_sphere.mp x.property
  rw [dist_zero_right] at h
  rw [outward,coordinates_sq,h,one_pow]

def unitEquiv : S ≃ UnitSphere where
  toFun x := ⟨outward x,coordinates_unit x⟩
  invFun q := ⟨vector q.val,by
    rw [Metric.mem_sphere,dist_zero_right]
    have h := coordinates_sq (vector q.val)
    rw [coord_vec,q.property] at h
    nlinarith [norm_nonneg (vector q.val)]⟩
  left_inv x := Subtype.ext (vec_coord x.val)
  right_inv q := Subtype.ext (coord_vec q.val)

def reverseUnit : UnitSphere ≃ UnitSphere where
  toFun q := ⟨-q.val,by simpa [sq] using q.property⟩
  invFun q := ⟨-q.val,by simpa [sq] using q.property⟩
  left_inv q := Subtype.ext (neg_neg q.val)
  right_inv q := Subtype.ext (neg_neg q.val)

/-- True means inward. -/
def placement (b : Bool) : S ≃ UnitSphere :=
  if b then unitEquiv.trans reverseUnit else unitEquiv

def base (b : Bool) : SphereQ.Map := fun x => (placement b x).val

theorem base_regular (b : Bool) : Imm (base b) := by
  cases b
  · exact outward_regular
  · exact inward_regular

def roundMap (p : Param) (i : Fin 5) (b : Bool) : SphereQ.Map :=
  fun x => center (z i) + radius p i • base b x

def roundMovie (γ : ℝ → Param) (i : Fin 5) (b : Bool) : SphereQ.Movie :=
  fun t => roundMap (γ t) i b

variable {p : Param} {i : Fin 5} {X : Pt} {r : ℝ}

theorem round_apply (p : Param) (i : Fin 5) (b : Bool) (x : S) :
    roundMap p i b x = surface p i (placement b x) := rfl

theorem round_injective (h : 0 < radiusSq p (z i)) (b : Bool) :
    Function.Injective (roundMap p i b) :=
  (surface_injective h).comp (placement b).injective

theorem round_imm (h : 0 < radiusSq p (z i)) (b : Bool) : Imm (roundMap p i b) := by
  have hb := base_regular b
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun _ : S => radius p i) := contMDiff_const
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ,Y) ∞ (roundMap p i b) :=
    (contMDiff_const (c := center (z i))).add
      (hc.smul hb.1)
  refine ⟨hs,fun x => (inj_iff _ x (hs x)).mpr ?_⟩
  have hd := ((stereo_deriv hb.1 x).differentiableAt (by simp)).hasFDerivAt
  have hd' := (hd.const_smul (radius p i)).const_add (center (z i))
  change Function.Injective (fderiv ℝ (fun y => center (z i) +
    (radius p i • (base b ∘ (chartAt P x).symm)) y) (chartAt P x x))
  rw [hd'.fderiv]
  exact (similarity_regular h).comp ((inj_iff _ x (hb.1 x)).mp (hb.2 x))

theorem round_regular {γ : ℝ → Param} (hc : ContDiff ℝ ∞ γ)
    (hr : ∀ t, 0 < radiusSq (γ t) (z i)) (b : Bool) : Regular (roundMovie γ i b) := by
  have hs : ContDiff ℝ ∞ (fun t => radius (γ t) i) :=
    contDiff_iff_contDiffAt.mpr fun t => (radius_smooth (hr t)).comp t hc.contDiffAt
  have hb := base_regular b
  refine ⟨?_,fun t => round_imm (hr t) b⟩
  exact (contMDiff_const (c := center (z i))).add
    ((hs.contMDiff.comp contMDiff_fst).smul (hb.1.comp contMDiff_snd))

theorem round_allowed {γ : ℝ → Param} (hc : ContDiff ℝ ∞ γ)
    (hr : ∀ t, 0 < radiusSq (γ t) (z i)) (b : Bool) :
    Allowed Set.univ (roundMovie γ i b) := by
  have h := round_regular hc hr b
  exact ⟨h.1,fun t => ⟨h.2 t,free_of_injective (round_injective (hr t) b),
    fun _ => Set.mem_univ _⟩⟩

def assembledFive (p : Param) (b : Fin 5 → Bool) (a : Fin 5 × S) :=
  roundMap p a.1 (b a.1) a.2

def assembledFour (p : Param) (b : Fin 4 → Bool) (a : Fin 4 × S) :=
  roundMap p ((4 : Fin 5).succAbove a.1) (b a.1) a.2

theorem distinct_reparam {A B : Type} (e : A ≃ B) (f : B → Pt) (X : Pt) :
    fourDistinct (f ∘ e) X ↔ fourDistinct f X := by
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ⟨e ∘ a,e.injective.comp ha,hx⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨e.symm ∘ a,e.symm.injective.comp ha,fun k => by simp [hx]⟩

theorem count_reparam {A B : Type} (e : A ≃ B) (f : B → Pt) (X : Pt) :
    {a | (f ∘ e) a = X}.ncard = {b | f b = X}.ncard := by
  apply Set.ncard_congr (fun a _ => e a)
  · exact fun _ h => h
  · exact fun _ _ _ _ he => e.injective he
  · intro b hb
    exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply b⟩

theorem oriented_five (p : Param) (b : Fin 5 → Bool) (X : Pt) :
    fourDistinct (assembledFive p b) X ↔ fourDistinct (fiveMap p) X :=
  distinct_reparam (Equiv.prodCongrRight (fun i => placement (b i))) (fiveMap p) X

theorem oriented_four (p : Param) (b : Fin 4 → Bool) (X : Pt) :
    fourDistinct (assembledFour p b) X ↔ fourDistinct (fourMap p 4) X :=
  distinct_reparam (Equiv.prodCongrRight (fun i => placement (b i))) (fourMap p 4) X

theorem Scale.oriented_events (h : Scale r) (b : Fin 5 → Bool) :
    {t | ∃ X, fourDistinct (assembledFive (loop r t) b) X}.ncard = 10 := by
  simp_rw [oriented_five]
  exact source_exactly_ten h.pos h.small

theorem Scale.oriented_fiber (h : Scale r) (b : Fin 5 → Bool) (s : Bool) (i : Fin 5) :
    {a | assembledFive (crossing r s i) b a = crossingPt r s i}.ncard = 4 := by
  exact (count_reparam (Equiv.prodCongrRight (fun i => placement (b i)))
    (fiveMap (crossing r s i)) (crossingPt r s i)).trans (event_fiber h.pos h.small s i)

theorem Scale.oriented_loop (h : Scale r) (i : Fin 5) (b : Bool) :
    Allowed Set.univ (roundMovie (loop r) i b) :=
  round_allowed (loop_smooth r) (fun t => (h.loop_ready t).positive i) b

end TestSpheres
