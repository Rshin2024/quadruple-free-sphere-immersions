import Finger
import Zoom

/-!
# Following the center back to the original background

A deformation supported on a closed foot disk which misses all
three marked source points cannot bring any part of that disk to
the marked value. This gives uniform clearance around the triple
for the entire withdrawal.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Trace)

variable {u : U} {f g : Map} {F : Movie} {C : Set S} {a b t : ℝ}

theorem interval_trace (h : SphereQ.Regular F) (hi : ∀ s x, F s x ∈ u)
    (hab : a ≤ b) (hh : ∀ s ∈ Icc a b, Free (F s)) {c : ℝ → Y}
    (hc : ContDiff ℝ ∞ c) (hs : ∀ s ∈ Icc a b, c s ∉ range (F s)) :
    Trace u (F a) (c a) (F b) (c b) := by
  let φ := fun s => a + Real.smoothTransition s * (b-a)
  have hm : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hr (s) : φ s ∈ Icc a b := by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    unfold φ
    constructor <;> nlinarith
  refine ⟨fun s => F (φ s),c ∘ φ,⟨h.1.retime hm,fun s => ⟨h.2 _,hh _ (hr s),hi _⟩⟩,
    hc.comp hm,by simp [φ],by simp [φ],by simp [φ],by simp [φ],?_⟩
  exact fun t x hx => hs _ (hr t) ⟨x,hx⟩

namespace Data
variable (K : Data u f)

theorem retained (i : Fin 3) : K.points i ∉ K.support := by
  rintro ⟨p,hp,he⟩
  exact K.no_center _ (mem_closedBall_zero_iff.mp hp)
    ((congrArg f he).trans (K.mark.value i))

theorem avoids_support (h : Allowed u F) (hf : F 1 = f)
    (he : ∀ t x, x ∉ K.support → F t x = F 0 x)
    (s : ℝ) {x : S} (hx : x ∈ K.support) : F s x ≠ K.tube 0 := by
  have h₁ (i : Fin 3) : F s (K.points i) = K.tube 0 := by
    rw [he s _ (K.retained i),← he 1 _ (K.retained i),hf,K.mark.value]
  intro hq
  let p : Fin 4 → S := ![K.points 0,K.points 1,K.points 2,x]
  have hp (i : Fin 3) : p i.castSucc = K.points i := by fin_cases i <;> rfl
  have hd : Injective p := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
    · exact fun _ => rfl
    · rw [hp];intro e
      exact (K.retained l ((show x = K.points l from e) ▸ hx)).elim
    · rw [hp];intro e
      exact (K.retained k ((show x = K.points k from e.symm) ▸ hx)).elim
    · rw [hp,hp]
      exact fun h => congrArg Fin.castSucc (K.mark.distinct h)
  apply (h.good s).free (K.tube 0) p
  refine ⟨hd,fun i => ?_⟩
  refine Fin.lastCases hq (fun k => ?_) i
  rw [hp,h₁]

theorem transport_near (hj : FixedJoin u K.supportᶜ g f) :
    ∀ᶠ z in 𝓝 (K.tube 0), z ∉ range g → z ∉ range f ∧ Trace u g z f z := by
  obtain ⟨H,hH,h0,h1,hfix⟩ := hj
  have Hc : IsCompact K.support :=
    (isCompact_closedBall (0:P) _).image K.smooth_foot.continuous
  have hc : IsCompact (uncurry H '' (I ×ˢ K.support)) :=
    (isCompact_Icc.prod Hc).image hH.smooth.cont
  have hn : K.tube 0 ∉ uncurry H '' (I ×ˢ K.support) := by
    rintro ⟨⟨s,x⟩,⟨_,hx⟩,he⟩
    exact K.avoids_support hH h1 (by rw [h0];exact hfix) s hx he
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with z hz
  intro hg
  have hm (s) (hs : s ∈ I) : z ∉ range (H s) := by
    rintro ⟨x,hx⟩
    by_cases hx' : x ∈ K.support
    · exact hz ⟨(s,x),⟨hs,hx'⟩,hx⟩
    exact hg ⟨x,(hfix _ _ hx').symm.trans hx⟩
  rw [← h1,← h0]
  exact ⟨hm 1 ⟨zero_le_one,le_rfl⟩,interval_trace hH.regular
    (fun t => (hH.good t).inside) zero_le_one (fun t _ => (hH.good t).free)
    (c:=fun _ => z) contDiff_const hm⟩

end Data
end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.transport_near
