import SphereSplice

/-!
# The sharp event count

The last event of the given transverse movie is retained as a germ.
A smooth initial part is constructed using even sufficiency. This
argument never needs an auxiliary example or a relative perturbation
near an event. All transversality statements in this file concern the
quadruple events as specified in TransverseOn.
-/
noncomputable section
open Set Filter Function ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ

variable {F : Movie} {f g : Map}

theorem odd_to_one (hc : Cancellation) (h : Regular F) (ht : TransverseOn F 0 1)
    (h0 : Free (F 0)) (h1 : Free (F 1)) (hn : (times F 0 1).ncard % 2 = 1) :
    1 ∈ counts (F 0) (F 1) := by
  have hs : (times F 0 1).Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨t,hm,hmax⟩ := Set.exists_max_image _ id (ht.finite h) hs
  obtain ⟨y,q,A,ho⟩ := ht t hm
  obtain ⟨L,_,hl,hlt,hm',hr,h₁,_,hi,_⟩ := last_event h ho hm h0 h1 hmax
    (Q:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hltb := (hlt.trans hm').trans hr
  have ht' := ht.mono le_rfl hltb.le
  have hne : t ∉ times F 0 (t-window L) := fun h' => hlt.not_ge h'.1.2
  rw [hi,ncard_insert_of_notMem hne (ht'.finite h)] at hn
  have hj := even_suffices hc h hl.le ht' h0 h₁ (by omega)
  apply splice_single h hl hlt (hm'.trans hr) ho _ hj
  intro s hss hn'
  by_contra hbad
  have hp : s ∈ times F 0 1 := ⟨⟨hl.le.trans hss.1,hss.2⟩,hbad⟩
  rw [hi] at hp
  rw [← hss.1.antisymm (hp.resolve_left hn').1.2] at hbad
  exact hbad h₁

theorem one_achievable (hc : Cancellation) (hf : Good univ f) (hg : Good univ g)
    (hn : ¬Joined univ f g) : 1 ∈ counts f g := by
  obtain ⟨F,h,h0,h1⟩ := smale hf.imm hg.imm
  obtain ⟨G,hG,_,ht,he,hf'⟩ := general_position_fixed h isOpen_univ
    (fun _ _ => mem_univ _) (by rw [h0]; exact hf.free) (by rw [h1]; exact hg.free)
  rw [← he.trans h0,← hf'.trans h1] at hn ⊢
  have hA : Free (G 0) := by rw [he,h0]; exact hf.free
  have hB : Free (G 1) := by rw [hf',h1]; exact hg.free
  have ho := mt (even_suffices hc hG zero_le_one ht hA hB) hn
  exact odd_to_one hc hG ht hA hB (by omega)

theorem zero_iff : 0 ∈ counts f g ↔ Joined univ f g := by
  constructor
  · rintro ⟨F,h,ht,rfl,rfl,hn⟩
    have he := (ncard_eq_zero (ht.finite h)).mp hn
    apply h.free_interval (fun _ _ => mem_univ _) zero_le_one
    intro s hs
    by_contra hh
    have hp : s ∈ times F 0 1 := ⟨hs,hh⟩
    rw [he] at hp
    exact hp.elim
  rintro ⟨F,h,rfl,rfl⟩
  have he : times F 0 1 = ∅ :=
    eq_empty_of_forall_notMem fun s hs => hs.2 (h.good s).free
  refine ⟨F,h.regular,?_,rfl,rfl,by rw [he,ncard_empty]⟩
  intro s hs
  rw [he] at hs
  exact hs.elim

theorem minimum_one (hc : Cancellation) (hf : Good univ f) (hg : Good univ g)
    (hn : ¬Joined univ f g) : IsLeast (counts f g) 1 := by
  refine ⟨one_achievable hc hf hg hn,?_⟩
  intro n h
  exact Nat.one_le_iff_ne_zero.mpr fun e => hn (zero_iff.mp (e ▸ h))

/-- The target together with its parity and minimum-count refinements.
The endpoints may have nongeneric double and triple points. -/
def Classification : Prop :=
  TwoPathComponents ∧
  (∀ F : Movie, Regular F → TransverseOn F 0 1 → Free (F 0) → Free (F 1) →
    (Joined univ (F 0) (F 1) ↔ (times F 0 1).ncard % 2 = 0)) ∧
  (∀ f g : Map, Good univ f → Good univ g → ¬Joined univ f g →
    IsLeast (counts f g) 1)

theorem classification_of (hc : Cancellation) (hs : Separation) : Classification :=
  ⟨hc.components hs,fun _ h => parity_criterion hc hs h zero_le_one,
    fun _ _ => minimum_one hc⟩

end SphereQ
end
#print axioms SphereQ.zero_iff
#print axioms SphereQ.minimum_one
#print axioms SphereQ.classification_of
