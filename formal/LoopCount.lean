import LoopAction
import SphereSplice

/-!
# Counting transverse events under ambient changes and reversal
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops



structure Leg (F : Movie) (f g : Map) (n : ℕ) : Prop where
  reg : Regular F
  frozen : Frozen F f g
  begin_free : Free f
  end_free : Free g
  generic : TransverseOn F 0 1
  count : (times F 0 1).ncard = n

namespace Leg
variable {F G : Movie} {f g h : Map} {n m : ℕ} {t : ℝ} {M : Change}

theorem start (h : Leg F f g n) : F 0 = f := h.frozen.1 _ le_rfl
theorem finish (h : Leg F f g n) : F 1 = g := h.frozen.2 _ le_rfl

theorem interior (h : Leg F f g n) (ht : ¬Free (F t)) : t ∈ Ioo (0:ℝ) 1 := by
  rcases le_or_gt t 0 with hh|hh
  · exact (ht (by rw [h.frozen.1 t hh];exact h.begin_free)).elim
  rcases le_or_gt 1 t with hh'|hh'
  · exact (ht (by rw [h.frozen.2 t hh']; exact h.end_free)).elim
  exact ⟨hh,hh'⟩

theorem event (h : Leg F f g n) (ht : ¬Free (F t)) :
    ∃ y p A, Ordinary F t y p A :=
  h.generic _ ⟨Ioo_subset_Icc_self (h.interior ht),ht⟩

theorem shifted {X : Movie} {c d : ℝ} (h : Leg F f g n) (hc : c ≠ 0)
    (hm : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    (ht : ¬Free (X t)) (he : X =ᶠ[𝓝 t] act M c d F) :
    ∃ y p A, Ordinary X t y p A := by
  have hn : ¬Free (F (c*t+d)) :=
    fun h' => ht (by rw [he.eq_of_nhds];exact (act_free (hi _)).mpr h')
  obtain ⟨y,p,A,ha⟩ := h.event hn
  obtain ⟨B,hB⟩ := ordinary_act hm hi hc h.reg ha
  exact ⟨_,_,_,hB.congr_germ he⟩

theorem rotate (h : Leg F f g n) (hm : ContDiff ℝ ∞ M) (hi : ∀ t, Injective (M t))
    {f' g' : Map} (h0 : ∀ t ≤ 0, M t ∘ f = f') (h1 : ∀ t ≥ 1, M t ∘ g = g') :
    Leg (fun t => M t ∘ F t) f' g' n := by
  let H := fun t => M t ∘ F t
  have he : H = act M 1 0 F := by funext t x;simp [H,act]
  have hh (t) : Free (H t) ↔ Free (F t) := by
    rw [he,act_free (hi _),one_mul,add_zero]
  have hf : Frozen H f' g' :=
    ⟨fun t ht => by rw [show H t = M t ∘ F t from rfl,h.frozen.1 t ht,h0 t ht],
      fun t ht => by rw [show H t = M t ∘ F t from rfl,h.frozen.2 t ht,h1 t ht]⟩
  change Leg H f' g' n
  refine ⟨he.symm ▸ act_regular hm hi 1 0 h.reg,hf,?_,?_,?_,?_⟩
  · rw [← hf.1 0 le_rfl,hh,h.start];exact h.begin_free
  · rw [← hf.2 1 le_rfl,hh,h.finish];exact h.end_free
  · intro t ht
    exact h.shifted one_ne_zero hm hi ht.2 (EventuallyEq.of_eq he)
  have heq : times H 0 1 = times F 0 1 := by
    ext s
    exact and_congr Iff.rfl (not_congr (hh s))
  rw [heq,h.count]

theorem backward (h : Leg F f g n) : Leg (reverseAt F 1) g f n := by
  have HE : reverseAt F 1 = act (fun _ => ContinuousLinearMap.id ℝ Y) (-1) 1 F := by
    funext t x
    simp [act,reverseAt,sub_eq_neg_add]
  refine ⟨h.reg.reverseAt 1,⟨fun _ ht => h.frozen.2 _ (by linarith),
    fun _ ht => h.frozen.1 _ (by linarith)⟩,h.end_free,h.begin_free,?_,?_⟩
  · intro s hs
    exact h.shifted (by norm_num : (-1:ℝ) ≠ 0) contDiff_const (fun _ => injective_id) hs.2
      (EventuallyEq.of_eq HE)
  rw [← h.count]
  refine Set.ncard_congr (fun t _ => 1-t) ?_ (fun _ _ _ _ e => sub_right_inj.mp e) ?_
  · exact fun t ht => ⟨⟨by linarith [ht.1.2],by linarith [ht.1.1]⟩, ht.2⟩
  intro s hs
  refine ⟨1-s,⟨⟨by linarith [hs.1.2],by linarith [hs.1.1]⟩,?_⟩,by ring⟩
  change ¬ Free (F (1-(1-s)))
  rw [sub_sub_cancel]
  exact hs.2

end Leg

end SphereQ.Loops
end
