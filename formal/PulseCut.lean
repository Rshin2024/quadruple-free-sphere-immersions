import PulsePause

/-!
# Cutting at an identity slice

The affine rescalings are strictly increasing. Each sends its hits
injectively into the original finite set and misses at least one hit
on the other side of the cut.
-/

noncomputable section
namespace SphereQ.Loops.Pulse
open Set Filter Function Topology
open scoped ContDiff Manifold

def rescale (a b t : ℝ) := (1-t)*a+t*b
def relocate (a b : ℝ) (z : Place) : Place := (rescale a b z.1,z.2)

variable {q : QuaternionPath} {a b t : ℝ} {z : Place}

theorem rescale_range (hab : a < b) (ht : t ∈ interval) :
    rescale a b t ∈ Icc a b := by
  unfold rescale
  have h := mul_nonneg ht.1 (sub_pos.mpr hab).le
  have h' := mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hab).le
  exact ⟨by linarith,by linarith⟩

theorem rescale_strict (hab : a < b) : StrictMono (rescale a b) := by
  intro t s hts
  unfold rescale
  linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hts)]

theorem relocate_injective (hab : a < b) : Injective (relocate a b) := by
  intro u v he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact Prod.ext ((rescale_strict hab).injective h1) h2

theorem rescale_derivative (a b t : ℝ) : HasDerivAt (rescale a b) (b-a) t := by
  have h := (((hasDerivAt_id' t).const_sub 1).mul_const a).add ((hasDerivAt_id' t).mul_const b)
  exact h.congr_deriv (by ring)

theorem cut_map (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    MapsTo (relocate a b) (hits (cut q a b)) (hits q) :=
  fun _ hz => ⟨Icc_subset_Icc ha hb (rescale_range hab hz.1),hz.2⟩

theorem cut_generic (h : Generic q) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h0 : ∀ x, q a x = identitySpin) (h1 : ∀ x, q b x = identitySpin) :
    Generic (cut q a b) := by
  have hm := cut_map (q := q) hab ha hb
  refine ⟨cut_loop h.loop h0 h1,?_,?_⟩
  · intro z hz
    obtain ⟨c,p,he,hi⟩ := h.trans _ (hm hz)
    refine ⟨c,p,he,?_⟩
    change Injective (fderiv ℝ (view (q ∘ rescale a b) c) (z.1,p))
    rw [reparam_derivative h.loop c p (rescale_derivative a b z.1)]
    exact hi.comp (speed_injective (sub_pos.mpr hab).ne')
  · intro u hu v hv he
    apply relocate_injective hab
    exact h.times (hm hu) (hm hv) (congrArg (rescale a b) he)

theorem cut_strict (h : Generic q) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : z ∈ hits q) (ho : z.1 ∉ Icc a b) :
    (hits (cut q a b)).ncard < (hits q).ncard := by
  have hi : InjOn (relocate a b) (hits (cut q a b)) := (relocate_injective hab).injOn
  rw [← hi.ncard_image]
  apply Set.ncard_lt_ncard _ h.finite
  refine ⟨(cut_map hab ha hb).image_subset,fun hs => ?_⟩
  obtain ⟨w,hw,he⟩ := hs hz
  apply ho
  rw [← he]
  exact rescale_range hab hw.1

theorem split_time (h : Generic q) {u v : Place} (hu : u ∈ hits q) (hv : v ∈ hits q)
    (hne : u ≠ v) :
    ∃ s ∈ Ioo (0:ℝ) 1, s ∉ Prod.fst '' hits q ∧
      (∃ z ∈ hits q, z.1 < s) ∧ (∃ z ∈ hits q, s < z.1) := by
  have ht : u.1 ≠ v.1 := fun he => hne (h.times hu hv he)
  have step {x y : Place} (hx : x ∈ hits q) (hy : y ∈ hits q) (hl : x.1 < y.1) :
      ∃ s ∈ Ioo (0:ℝ) 1, s ∉ Prod.fst '' hits q ∧
        (∃ z ∈ hits q, z.1 < s) ∧ (∃ z ∈ hits q, s < z.1) := by
    obtain ⟨s,hs,hn⟩ := (Set.Ioo_infinite hl).exists_notMem_finite (h.finite.image Prod.fst)
    exact ⟨s,⟨hx.1.1.trans_lt hs.1,hs.2.trans_le hy.1.2⟩,hn,⟨x,hx,hs.1⟩,⟨y,hy,hs.2⟩⟩
  exact ht.lt_or_gt.elim (step hu hv) (step hv hu)

end SphereQ.Loops.Pulse
