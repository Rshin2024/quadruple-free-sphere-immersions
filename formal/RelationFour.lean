import RelationSigns

/-!
# The four-test on actual pointed classes

Both negative-side omissions compare the same two smooth sphere maps.
The reverse comparison is made on that same mounted experiment. The
only input about operations is the local evaluation of those insertions.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open TestSpheres (Scale eligible firstFour velocity)

variable {a : Y} {D : Operations a} {w : S → Bool} {m : ℕ} {β : Bool}
  {f : Map} {x : S} {W : Window f x ({a}ᶜ)} {r : ℝ}

theorem window_positive {L : ℝ} (hL : 0 < L) : 0 < window L := by
  unfold window
  positivity

theorem four_same (hf : Good ({a}ᶜ) f) (h : Scale r) (b : Signs) {t v : ℝ}
    (ht : (t < 0 ∧ v < 0) ∨ (0 < t ∧ 0 < v)) :
    Joined ({a}ᶜ) (W.four r b t) (W.four r b v) := by
  have H {t v : ℝ} (hle : t ≤ v) (hs : (t < 0 ∧ v < 0) ∨ (0 < t ∧ 0 < v)) :
      Joined ({a}ᶜ) (W.four r b t) (W.four r b v) := by
    apply (W.four_regular hf.imm h b).free_interval (W.four_inside hf h b) hle
    intro z hz
    by_contra hh
    have hm : z ∈ singular (W.four r b) := hh
    rw [W.four_times hf.free h,mem_singleton_iff] at hm
    rcases hs with hs|hs <;> linarith [hz.1,hz.2]
  rcases le_total t v with hl|hl
  · exact H hl ht
  exact (H hl (ht.imp And.symm And.symm)).symm

theorem Evaluate.four_step (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (b : Signs) {s : Bool} {k : Fin 4} (hk : eligible s k) :
    Evaluated D (b ∘ firstFour) k
      (W.four r (assign w x b) (-velocity s*r)) (W.four r (assign w x b) (velocity s*r)) := by
  obtain ⟨M,hM⟩ := W.four_cross hf h s (assign w x b) hk
  obtain ⟨L,⟨hL,hj⟩,hA,hE⟩ :=
    (hM.and ((W.four_access ha h M).and (hD.four W hf ha h s (assign w x b) k hk M))).exists
  obtain ⟨η,he,hev⟩ := hE hL hA
  rw [assign_twice] at hev
  have hp := window_positive hL.1
  intro c hc
  have hin : At ({a}ᶜ) (fourIn W r s (assign w x b) L) c := by
    change At _ (W.four r (assign w x b) (-velocity s * window L)) _
    apply hc.transport
    apply four_same hf h (assign w x b)
    cases s <;> simp [velocity,h.pos,hp]
  apply (hev c hin).transport
  apply (hj η he).symm.trans
  apply four_same hf h (assign w x b)
  cases s <;> simp [velocity,h.pos,hp]

theorem Evaluate.four_forward (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (b : Signs) {k : Fin 4} (hk : eligible true k)
    {c : Pointed a} (hc : At ({a}ᶜ) f c) :
    At ({a}ᶜ) (W.four r (assign w x b) r) (D (count (b ∘ firstFour)) (b (firstFour k)) c) := by
  have hstep := hD.four_step hf ha h b hk
  simp only [velocity,if_true,neg_one_mul,one_mul] at hstep
  exact hstep c (hc.transport (W.four_start hf h (assign w x b) (neg_neg_of_pos h.pos)).symm)

theorem Evaluate.pattern_forward (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (hm : m ≤ 4) {c : Pointed a} (hc : At ({a}ᶜ) f c) :
    At ({a}ᶜ) (W.four r (assign w x (pattern m)) r) (op D m c) := by
  have hh := hD.four_forward hf ha h (pattern m) (k := 2) (by decide) hc
  rw [pattern_count hm,pattern_left hm] at hh
  exact hh

theorem Available.bound (h : Available m β) : m ≤ 4 := by
  cases β <;> simp [Available] at h <;> omega

theorem Evaluate.same (hD : Evaluate D w) (hβ : Available m β) : D m β = op D m := by
  funext c
  obtain ⟨f,x,W,hf,_,ha⟩ := Mount.in_class a c
  obtain ⟨r,h⟩ := TestSpheres.scale_exists
  have ho := hD.pattern_forward hf.good ha h hβ.bound hf
  have hx (k : Fin 4) (hk : eligible true k) :
      D m (pattern m (firstFour k)) c = op D m c := by
    have he := hD.four_forward hf.good ha h (pattern m) hk hf
    rw [pattern_count hβ.bound] at he
    exact he.unique ho (Joined.refl ho.good)
  rcases pattern_other hβ.bound β hβ with rfl|rfl
  · exact hx 0 (by decide)
  exact hx 2 (by decide)

theorem Evaluate.involutive (hD : Evaluate D w) (hm : m ≤ 4) :
    Function.Involutive (op D m) := by
  intro c
  obtain ⟨f,x,W,hf,_,ha⟩ := Mount.in_class a c
  obtain ⟨r,h⟩ := TestSpheres.scale_exists
  have ho := hD.pattern_forward hf.good ha h hm hf
  have he := hD.four_step hf.good ha h (pattern m) (s := false) (k := 1) (by decide)
  simp only [velocity,Bool.false_eq_true,if_false,neg_neg,one_mul,neg_one_mul] at he
  have hs := he _ ho
  rw [hD.same (available _ _),pattern_count hm] at hs
  exact hs.unique hf (W.four_start hf.good h _ (neg_neg_of_pos h.pos))

end SphereQ.Insertion
