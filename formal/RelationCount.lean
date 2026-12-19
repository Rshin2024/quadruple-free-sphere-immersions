import RelationFive

/-!
# Counting two kinds of events on a genuine movie

The local rule is applied only on arbitrarily short crossing windows.
At each stage the last event is removed and both adjacent event-free
intervals are handled using the given regular movie. The two exponents
are the actual cardinalities of the classified sets of times.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology
open TestSpheres (Scale eventTime)
open Mount

variable {a : Y} {F : Movie} {u : U} {s t : ℝ}
  {r : ℝ} {f : Map} {x : S} {W : Window f x ({a}ᶜ)}

theorem counted (hF : Regular F) (hu : ∀ t x, F t x ∈ u) (hst : s ≤ t)
    (ht : TransverseOn F s t) (hs : Free (F s)) (he : Free (F t))
    (P : Set ℝ) {A B : Classes u → Classes u} (hc : Function.Commute A B)
    (hr : ∀ z ∈ singular F, ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ c, At u (F (z-window L)) c →
      (z ∈ P → At u (F (z+window L)) (A c)) ∧ (z ∉ P → At u (F (z+window L)) (B c)))
    {c : Classes u} (hi : At u (F s) c) :
    At u (F t) (A^[(times F s t ∩ P).ncard] (B^[(times F s t \ P).ncard] c)) := by
  generalize hn : (times F s t).ncard = n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases eq_empty_or_nonempty (times F s t) with hem|hne
    · simp only [hem,empty_inter,empty_sdiff,ncard_empty,Function.iterate_zero,id_eq]
      apply hi.transport
      apply hF.free_interval hu hst
      intro v hv
      by_contra hh
      have hm : v ∈ times F s t := ⟨hv,hh⟩
      rw [hem] at hm
      exact hm.elim
    obtain ⟨z,hz,hmax⟩ := exists_max_image _ id (ht.finite hF) hne
    obtain ⟨y,p,D,hD⟩ := ht z hz
    obtain ⟨L,hL,h1,h2,h3,h4,h5,_,h6,h7⟩ :=
      last_event hF hD hz hs he hmax (hr z hz.2)
    have ht' := ht.mono le_rfl (h2.trans (h3.trans h4)).le
    have hfin := ht'.finite hF
    have hno : z ∉ times F s (z-window L) := fun hh => h2.not_ge hh.1.2
    have hn' : (times F s (z-window L)).ncard < n := by
      rw [h6,ncard_insert_of_notMem hno hfin] at hn
      omega
    have hpre := ih _ hn' h1.le ht' h5 rfl
    have hpost := hL _ hpre
    have hj : Joined u (F (z+window L)) (F t) := by
      apply hF.free_interval hu h4.le
      intro v hv
      by_contra hh
      have hm : v ∈ times F (z+window L) t := ⟨hv,hh⟩
      rw [h7] at hm
      exact hm.elim
    let T := times F s (z-window L)
    rw [h6]
    by_cases hh : z ∈ P
    · have hI : insert z T ∩ P = insert z (T ∩ P) := by
        ext v
        simp only [mem_inter_iff,mem_insert_iff]
        grind
      have hO : insert z T \ P = T \ P := by
        ext v
        simp only [Set.mem_sdiff,mem_insert_iff]
        grind
      rw [hI,hO,ncard_insert_of_notMem (fun h => hno h.1) (hfin.inter_of_left _),
        Function.iterate_succ_apply']
      exact (hpost.1 hh).transport hj
    · have hI : insert z T ∩ P = T ∩ P := by
        ext v
        simp only [mem_inter_iff,mem_insert_iff]
        grind
      have hO : insert z T \ P = insert z (T \ P) := by
        ext v
        simp only [Set.mem_sdiff,mem_insert_iff]
        grind
      rw [hI,hO,ncard_insert_of_notMem (fun h => hno h.1) (hfin.sdiff (t := P)),
        Function.iterate_succ_apply',hc.iterate_left _ _]
      exact (hpost.2 hh).transport hj

theorem selected_count (hf : Free f) (h : Scale r) (B b : Signs) :
    (times (W.five r B) 0 (805*r) ∩ {t | selected r b t}).ncard = 5 := by
  classical
  let choose : Fin 5 → Bool := fun i => decide (high r b true i)
  let F := fun i => eventTime r (choose i) i
  have hi : Function.Injective F := by
    intro i j he
    exact (Prod.mk.inj (TestSpheres.event_injective h.pos h.small
      (a₁ := (choose i,i)) (a₂ := (choose j,j)) he)).2
  have he (i : Fin 5) (s : Bool) : high r b s i ↔ choose i = s := by
    cases s
    · rw [high_pair h]
      simp [choose]
    simp [choose]
  have ht (s : Bool) (i : Fin 5) : eventTime r s i ∈ times (W.five r B) 0 (805*r) := by
    refine ⟨?_,?_⟩
    · cases s
      · have hw := TestSpheres.bottom_time h.pos h.small i
        exact ⟨by linarith [h.pos],by linarith [h.pos]⟩
      · have hw := TestSpheres.top_time h.pos h.small i
        exact ⟨by linarith [h.pos],by linarith [h.pos]⟩
    rw [W.loop_times hf h]
    exact ⟨(s,i),rfl⟩
  have hh : times (W.five r B) 0 (805*r) ∩ {t | selected r b t} = range F := by
    ext t
    constructor
    · rintro ⟨_,s,i,rfl,hi⟩
      exact ⟨i,by rw [← (he i s).mp hi]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨ht _ i,choose i,i,rfl,(he i _).mpr rfl⟩
  rw [hh,ncard_range_of_injective hi,Nat.card_fin]

theorem unselected_count (hf : Good ({a}ᶜ) f) (h : Scale r) (B b : Signs) :
    (times (W.five r B) 0 (805*r) \ {t | selected r b t}).ncard = 5 := by
  have hf' := (W.five_transverse hf h B 0 (805*r)).finite (W.five_regular hf.imm h B)
  have he := ncard_inter_add_ncard_sdiff_eq_ncard _ {t | selected r b t} hf'
  rw [selected_count hf.free h B b,W.five_interval_count hf.free h] at he
  omega

end SphereQ.Insertion
