import AccessAvoid

/-!
# Transverse paths in the allowed target

The perturbation keeps both whole tails fixed. The excluded set can be
empty, a puncture, or more generally countable. Every hit is transverse
in the finite atlas and is isolated in time.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

def contacts (f : Map) (γ : Arc) := {z : ℝ × S | z.1 ∈ Icc (0 : ℝ) 1 ∧ f z.2 = γ z.1}
def hits (f : Map) (γ : Arc) := {t : ℝ | γ t ∈ range f}

structure Passage (u : U) (f : Map) (a b : Y) (γ : Arc) : Prop where
  smooth : ContDiff ℝ ∞ γ
  before : ∀ t ≤ 0, γ t = a
  after : ∀ t ≥ 1, γ t = b
  inside : ∀ t, γ t ∈ u
  left : a ∉ range f
  right : b ∉ range f
  transverse : Transverse f γ
  simple : Simple f γ

variable {u : U} {f : Map} {a b : Y} {γ : Arc} {t : ℝ} {x : S}

theorem Passage.time (h : Passage u f a b γ) (ht : t ∈ hits f γ) :
    t ∈ Ioo (0 : ℝ) 1 := by
  change γ t ∈ range f at ht
  exact ⟨lt_of_not_ge fun hn => h.left (h.before _ hn ▸ ht),
    lt_of_not_ge fun hn => h.right (h.after _ hn ▸ ht)⟩

theorem Passage.single (h : Passage u f a b γ) (hx : f x = γ t) :
    ∀ y, f y = f x → y = x :=
  fun y hy => h.simple t (h.time ⟨x,hx⟩) y x (hy.trans hx) hx

theorem Passage.contacts_finite (h : Passage u f a b γ) (hf : Imm f) :
    (contacts f γ).Finite := by
  have hc : IsCompact (contacts f γ) := by
    have he : contacts f γ = (Icc (0 : ℝ) 1 ×ˢ univ) ∩
        {z : ℝ × S | f z.2 = γ z.1} := by ext z; simp [contacts]
    rw [he]
    exact (isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_eq (hf.1.continuous.comp continuous_snd)
        (h.smooth.continuous.comp continuous_fst))
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change f x = γ t at hx
  obtain ⟨i,hi⟩ := atlas x
  let c := origin i
  let k := chartAt P c
  let z := (t,k x)
  let g := meeting f γ c
  have he : f (param c (k x)) = γ t := (congrArg f (k.left_inv hi)).trans hx
  have hd := h.transverse i t (h.time ⟨x,hx⟩) (k x) he
  have hs : ContDiffAt ℝ ∞ g z := (meeting_smooth hf h.smooth c).contDiffAt
  have hdim : Module.finrank ℝ (ℝ × P) = Module.finrank ℝ Y := by
    simp [P,Y,Module.finrank_prod]
  obtain ⟨A,ha⟩ := ChartMovie.Crossing.derivative_equiv hs hd hdim
  let e := hs.toOpenPartialHomeomorph _ ha (by simp)
  have hz : z ∈ e.source := hs.mem_toOpenPartialHomeomorph_source ha (by simp)
  have hm : ContinuousAt (fun w : ℝ × S => (w.1,k w.2)) (t,x) :=
    continuousAt_fst.prodMk ((k.continuousAt hi).comp (f := Prod.snd) continuousAt_snd)
  have hloc : ∀ᶠ w in 𝓝 (t,x), w ∈ contacts f γ → w = (t,x) := by
    filter_upwards [hm.eventually_mem (e.open_source.mem_nhds hz),
      (continuous_snd.tendsto (t,x)).eventually (k.open_source.eventually_mem hi)] with w hw hkw
    intro hc'
    have hh : g (w.1,k w.2) = 0 := by
      change f (k.symm (k w.2)) - γ w.1 = 0
      rw [k.left_inv hkw,hc'.2,sub_self]
    have eq : (w.1,k w.2) = z := e.injOn hw hz (hh.trans (sub_eq_zero.mpr he).symm)
    exact Prod.ext (Prod.mk.inj eq).1 (k.injOn hkw hi (Prod.mk.inj eq).2)
  obtain ⟨V,hV,ho,hm'⟩ := _root_.mem_nhds_iff.mp hloc
  refine ⟨V,ho,Set.ext fun w => ?_⟩
  constructor
  · exact fun hw => hV hw.1 hw.2
  · rintro rfl
    exact ⟨hm',ht,hx⟩

theorem Passage.finite (h : Passage u f a b γ) (hf : Imm f) : (hits f γ).Finite := by
  apply ((h.contacts_finite hf).image Prod.fst).subset
  rintro s ⟨y,hy⟩
  exact ⟨(s,y),⟨Ioo_subset_Icc_self (h.time ⟨y,hy⟩),hy⟩,rfl⟩

def base (a b : Y) : Arc := fun t => a + Real.smoothTransition t • (b-a)

theorem base_smooth (a b : Y) : ContDiff ℝ ∞ (base a b) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

theorem passage (hf : Imm f) (hr : Pairs f) (hu : uᶜ.Countable)
    (ha : a ∈ u \ range f) (hb : b ∈ u \ range f) :
    ∃ γ, Passage u f a b γ := by
  let g := base a b
  have hs : ContDiff ℝ ∞ g := base_smooth _ _
  obtain ⟨B,⟨ht,h₁,h₂⟩,_⟩ := small_choice
    ((transverse_ae hf hs).and ((simple_ae hf hr hs).and (avoid_ae hs hu)))
    (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hL (t : ℝ) (ht : t ≤ 0) : shift g B t = a := by
    have h0 : t ∉ Ioo (0 : ℝ) 1 := fun h => ht.not_gt h.1
    simp [shift,g,base,cutoff_off h0,Real.smoothTransition.zero_of_nonpos ht]
  have hR (t : ℝ) (ht : 1 ≤ t) : shift g B t = b := by
    have h0 : t ∉ Ioo (0 : ℝ) 1 := fun h => ht.not_gt h.2
    simp [shift,g,base,cutoff_off h0,Real.smoothTransition.one_of_one_le ht]
  refine ⟨shift g B,shift_smooth hs B,hL,hR,?_,ha.2,hb.2,ht,h₁⟩
  intro t
  rcases le_or_gt t 0 with h|h
  · rw [hL _ h]; exact ha.1
  rcases le_or_gt 1 t with h'|h'
  · rw [hR _ h']; exact hb.1
  exact h₂ t ⟨h,h'⟩

end SphereQ.Access
end
#print axioms SphereQ.Access.passage
#print axioms SphereQ.Access.Passage.finite
