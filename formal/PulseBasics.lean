import LoopAtom

/-!
# Isolated negative-axis intersections of quaternion fields

The loops are defined at all real times. Only hits on the closed unit
interval count. The scalar coordinate is strictly negative at a hit,
since the whole quaternion is nonzero.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open scoped Manifold ContDiff

abbrev interval := Icc (0:ℝ) 1
abbrev Place := ℝ × S
abbrev Chart := ℝ × P

def im : W →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := imag
    map_add' := by intro u v; ext i; fin_cases i <;> rfl
    map_smul' := by intro c u; ext i; fin_cases i <;> rfl }

def re : W →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] theorem im_quat (a : ℝ) (v : V) : im (quat a v) = v := qt_imag _ _
@[simp] theorem re_quat (a : ℝ) (v : V) : re (quat a v) = a := rfl
@[simp] theorem quat_eta (v : W) : quat (re v) (im v) = v := qt_eta _
@[simp] theorem re_one : re identitySpin = 1 := by rw [← qt_identity,re_quat]
@[simp] theorem im_one : im identitySpin = 0 := by rw [← qt_identity,im_quat]
@[simp] theorem pair_zero : quat 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem one_ne : identitySpin ≠ 0 := by
  intro he
  have h := re_one
  rw [he,map_zero] at h
  exact zero_ne_one h

theorem parts_zero {w : W} (hr : re w = 0) (hi : im w = 0) : w = 0 := by
  rw [← quat_eta w,hr,hi,pair_zero]

theorem quat_ne {a : ℝ} {v : V} (h : v = 0 → a ≠ 0) : quat a v ≠ 0 := by
  intro he
  exact h ((im_quat a v).symm.trans ((congrArg im he).trans (map_zero im)))
    ((re_quat a v).symm.trans ((congrArg re he).trans (map_zero re)))

def hits (q : QuaternionPath) := {z : Place | z.1 ∈ interval ∧ re (q z.1 z.2) ≤ 0 ∧ im (q z.1 z.2) = 0}

def view (q : QuaternionPath) (c : S) (z : Chart) := im (q z.1 (param c z.2))

def Transverse (q : QuaternionPath) (z : Place) :=
  ∃ c p, param c p = z.2 ∧ Injective (fderiv ℝ (view q c) (z.1,p))

structure Generic (q : QuaternionPath) : Prop where
  loop : QuaternionLoop q
  trans : ∀ z ∈ hits q, Transverse q z
  times : InjOn Prod.fst (hits q)

variable {q r : QuaternionPath} {z : Place} {t : ℝ}

theorem hit_neg (h : QuaternionLoop q) (hz : z ∈ hits q) : re (q z.1 z.2) < 0 :=
  lt_of_le_of_ne hz.2.1 fun he => h.nonzero _ _ (parts_zero he hz.2.2)

theorem hit_interior (h : QuaternionLoop q) (hz : z ∈ hits q) : z.1 ∈ Ioo (0:ℝ) 1 := by
  have hh := hz.2.1
  refine ⟨lt_of_le_of_ne hz.1.1 ?_,lt_of_le_of_ne hz.1.2 ?_⟩
  · intro he
    rw [← he,h.start,re_one] at hh
    linarith
  · intro he
    rw [he,h.finish,re_one] at hh
    linarith

theorem compact_hits (h : QuaternionLoop q) : IsCompact (hits q) := by
  have hc : Continuous (uncurry q) := h.smooth.continuous
  exact (isCompact_Icc.prod (isCompact_univ (X := S))).inter_right
    ((isClosed_le (re.continuous.comp hc) continuous_const).inter
      (isClosed_eq (im.continuous.comp hc) continuous_const)) |>.of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (re.continuous.comp hc) continuous_const).inter
          (isClosed_eq (im.continuous.comp hc) continuous_const)))
      (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,hz.2⟩)

theorem im_smooth (h : QuaternionLoop q) : ContMDiff Scene 𝓘(ℝ,V) ∞ (im ∘ uncurry q) :=
  im.contMDiff.comp h.smooth

theorem re_smooth (h : QuaternionLoop q) : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (re ∘ uncurry q) :=
  re.contMDiff.comp h.smooth

theorem view_smooth (h : QuaternionLoop q) (c : S) : ContDiff ℝ ∞ (view q c) := by
  have h1 : ContMDiff 𝓘(ℝ,ℝ × P) 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ P) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ,ℝ × P) 𝓘(ℝ,P) ∞ (@Prod.snd ℝ P) := contDiff_snd.contMDiff
  exact ((im_smooth h).comp (h1.prodMk ((param_smooth c).comp h2))).contDiff

theorem retimed_smooth (h : QuaternionLoop q) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry (q ∘ φ)) :=
  h.smooth.comp (f := fun z : Place => (φ z.1,z.2))
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem retimed (h : QuaternionLoop q) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : QuaternionLoop (q ∘ φ) :=
  ⟨retimed_smooth h hφ,fun _ => h.nonzero _,by simp [h0,h.start],by simp [h1,h.finish]⟩

theorem reversed (h : QuaternionLoop q) : QuaternionLoop (backward q) :=
  ⟨retimed_smooth h (φ := fun t => 1-t) (contDiff_const.sub contDiff_id),
    fun _ => h.nonzero _,by simp [backward,h.finish],by simp [backward,h.start]⟩

theorem still_loop : QuaternionLoop still :=
  ⟨contMDiff_const,fun _ _ => one_ne,fun _ => rfl,fun _ => rfl⟩

theorem cut_loop (h : QuaternionLoop q) {a b : ℝ} (ha : ∀ x, q a x = identitySpin)
    (hb : ∀ x, q b x = identitySpin) : QuaternionLoop (cut q a b) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (1-t)*a+t*b) := by fun_prop
  exact ⟨retimed_smooth h hs,fun _ => h.nonzero _,by simp [cut,ha],by simp [cut,hb]⟩

end SphereQ.Loops.Pulse
