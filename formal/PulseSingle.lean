import PulseClock

/-!
# Every transverse one-hit loop is an atom up to the pulse rules

A reversed atom reverses the time column. Exactly one of the two
choices has a derivative related to that of the given loop by a
positive change of the imaginary coordinates.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open scoped ContDiff Manifold

def clockAt (a : ℝ) (b : Bool) (t : ℝ) := if b then clock a t else 1-clock a t

variable {a t d : ℝ} {q : QuaternionPath} {z : Place} {U : QuaternionPath → Prop}

theorem placed_eq (a : ℝ) (u : S) (b : Bool) : placed a u b = atom u ∘ clockAt a b := by
  cases b <;> rfl

theorem clockAt_mem (ha : a ∈ Ioo (0:ℝ) 1) (b : Bool) (t : ℝ) : clockAt a b t ∈ interval := by
  unfold clockAt
  split
  · exact clock_mem ha t
  have h := clock_mem ha t
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem clockAt_mid (ha : a ∈ Ioo (0:ℝ) 1) (b : Bool) (ht : t ∈ interval) :
    clockAt a b t = 1/2 ↔ t = a := by
  rw [← clock_mid ha ht,clockAt]
  split
  · exact Iff.rfl
  constructor <;> intro he <;> linarith

theorem placed_hits (ha : a ∈ Ioo (0:ℝ) 1) (u : S) (b : Bool) :
    hits (placed a u b) = {(a,u)} := by
  rw [placed_eq]
  ext z
  constructor
  · rintro ⟨ht,hs,hi⟩
    obtain ⟨he,hx⟩ := atom_neg (clockAt_mem ha b z.1) (u := u) (x := z.2) hs hi
    exact Prod.ext ((clockAt_mid ha b ht).mp he) hx
  rintro rfl
  have h : ((1/2:ℝ),u) ∈ hits (atom u) := by rw [atom_hits]; exact mem_singleton _
  have he := (clockAt_mid ha b (Ioo_subset_Icc_self ha)).mpr rfl
  exact ⟨Ioo_subset_Icc_self ha,by simp only [comp_apply,he]; exact h.2.1,
    by simp only [comp_apply,he]; exact h.2.2⟩

theorem placed_derivative (ha : a ∈ Ioo (0:ℝ) 1) (u : S) (b : Bool) (c : S) (p : P) :
    fderiv ℝ (view (placed a u b) c) (a,p) =
      (fderiv ℝ (view (atom u) c) (1/2,p)).comp
        (speed (if b then 1/(2*a*(1-a)) else -(1/(2*a*(1-a))))) := by
  have hd : HasDerivAt (clockAt a b)
      (if b then 1/(2*a*(1-a)) else -(1/(2*a*(1-a)))) a := by
    cases b
    · exact (clock_derivative ha).const_sub 1
    exact clock_derivative ha
  rw [placed_eq,reparam_derivative (atom_loop u) c p hd,
    (clockAt_mid ha b (Ioo_subset_Icc_self ha)).mpr rfl]

theorem choose_direction {J K : Chart →L[ℝ] V} (hJ : Injective J) (hK : Injective K) (hd : 0 < d) :
    ∃ (b : Bool) (A : Mat), 0 < A.det ∧ A.comp J = K.comp (speed (if b then d else -d)) := by
  have dim : Module.finrank ℝ Chart = Module.finrank ℝ V := by
    simp [Chart,P,V,Module.finrank_prod]
  have hs : Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := J.toLinearMap)).mp hJ
  let E := (LinearEquiv.ofBijective J.toLinearMap ⟨hJ,hs⟩).toContinuousLinearEquiv
  let B := K.comp E.symm.toContinuousLinearMap
  have hb : Injective B := hK.comp E.symm.injective
  have hn : B.det ≠ 0 := fun he => Orthogonalize.det_zero_iff.mp he hb
  obtain ⟨b,hb'⟩ : ∃ b : Bool, 0 < B.det * (if b then d else -d) := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨false,mul_pos_of_neg_of_neg h (neg_neg_of_pos hd)⟩
    exact ⟨true,mul_pos h hd⟩
  let r := if b then d else -d
  let C := E.toContinuousLinearMap.comp ((speed r).comp E.symm.toContinuousLinearMap)
  have hc : C.det = r := by
    calc
      C.det = (speed r).det := LinearMap.det_conj (speed r).toLinearMap E.toLinearEquiv
      _ = r := speed_det _
  refine ⟨b,B.comp C,?_,?_⟩
  · have he : (B.comp C).det = B.det * C.det := LinearMap.det_comp _ _
    rw [he,hc]
    exact hb'
  · apply ContinuousLinearMap.ext
    intro v
    change K (E.symm (E (speed r (E.symm (E v))))) = K (speed r v)
    rw [E.symm_apply_apply,E.symm_apply_apply]

theorem one_hit (rules : PulseRules U) (h : Generic q) (he : hits q = {z}) : U q := by
  have hz : z ∈ hits q := by rw [he]; exact mem_singleton _
  have ht := hit_interior h.loop hz
  have hd : 0 < 1/(2*z.1*(1-z.1)) :=
    div_pos one_pos (mul_pos (mul_pos two_pos ht.1) (sub_pos.mpr ht.2))
  obtain ⟨c,p,hp,hq⟩ := h.trans z hz
  obtain ⟨b,A,hA,hm⟩ := choose_direction hq (atom_rank hp) hd
  have h2 : hits (placed z.1 z.2 b) = {z} := placed_hits ht z.2 b
  rw [← placed_derivative ht z.2 b c p] at hm
  exact (positive_match rules h.loop (placed_loop ht z.2 b) he h2 hp hq hA hm).mpr
    (placed_basic rules ht z.2 b)

end SphereQ.Loops.Pulse
