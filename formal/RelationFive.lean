import RelationFour

/-!
# The two choices at a five-sphere crossing

Each comparison uses the actual outgoing insertion. At an interior
event we select the ordinary finger before invoking the wall rule.
In particular a sign that occurs only once is never consumed by the
bubble. The function high marks the step using all M negative signs.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open TestSpheres (Scale eligible fifthResidual eventTime)

variable {a : Y} {D : Operations a} {w : S → Bool} {f : Map} {x : S} {W : Window f x ({a}ᶜ)}
  {r : ℝ} {b : Signs}

def high (r : ℝ) (b : Signs) (s : Bool) (i : Fin 5) : Prop :=
  if b i then fifthResidual r s i < 0 else 0 < fifthResidual r s i

def selected (r : ℝ) (b : Signs) (t : ℝ) : Prop :=
  ∃ s i, t = eventTime r s i ∧ high r b s i

theorem high_opposite (r : ℝ) (b : Signs) (i : Fin 5) :
    high r b false i ↔ (if b i then 0 < fifthResidual r true i else fifthResidual r true i < 0) := by
  unfold high
  rw [TestSpheres.fifth_opposite]
  split <;> simp

theorem high_pair (h : Scale r) (b : Signs) (i : Fin 5) :
    high r b false i ↔ ¬ high r b true i := by
  rw [high_opposite,high]
  have hn := TestSpheres.fifth_ne h.pos true i
  rcases hn.lt_or_gt with hn|hn <;> split <;> constructor <;> intro hp <;> linarith

theorem selected_at (h : Scale r) (b : Signs) (s : Bool) (i : Fin 5) :
    selected r b (eventTime r s i) ↔ high r b s i := by
  constructor
  · rintro ⟨t,j,he,hh⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (TestSpheres.event_injective h.pos h.small
      (a₁ := (s,i)) (a₂ := (t,j)) he)
    exact hh
  exact fun hh => ⟨s,i,rfl,hh⟩

theorem Evaluate.five_exterior (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (s : Bool) (i : Fin 5) (b : Signs)
    (hp : 0 < fifthResidual r s i) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ c, At ({a}ᶜ) (fiveIn W r s i (assign w x b) L) c →
      At ({a}ᶜ) (W.five r (assign w x b) (eventTime r s i + window L))
        (op D (count (b ∘ i.succAbove)) c) := by
  obtain ⟨k,hk⟩ : ∃ k, eligible s k := by cases s <;> decide
  obtain ⟨M,hM⟩ := W.five_cross hf h s i (assign w x b) hk
  filter_upwards [hM,W.five_access hf.imm ha h M,hD.exterior W hf ha h s i (assign w x b) k hk M]
    with L hL hA hE c hc
  obtain ⟨η,he,heval⟩ := hE hL.1 (hA.1 hp)
  rw [assign_twice] at heval
  have hv := heval c hc
  rw [hD.same (available _ _)] at hv
  exact hv.transport (hL.2.2 η he).symm

theorem Evaluate.five_interior (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (s : Bool) (i : Fin 5) (b : Signs) {k j : Fin 4} (hk : eligible s k)
    (hj : j ≠ k) (hb : b (i.succAbove j) ≠ b i) (hn : fifthResidual r s i < 0) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ c, At ({a}ᶜ) (fiveIn W r s i (assign w x b) L) c →
      At ({a}ᶜ) (W.five r (assign w x b) (eventTime r s i + window L))
        (op D (count (flip (b ∘ i.succAbove) j)) c) := by
  obtain ⟨M,hM⟩ := W.five_cross hf h s i (assign w x b) hk
  filter_upwards [hM,W.five_access hf.imm ha h M,hD.passage W hf ha h s i (assign w x b) k hk j hj (assign_ne w x hb) M]
    with L hL hA hE c hc
  obtain ⟨η,he,heval⟩ := hE hL.1 (hA.2 hn)
  rw [assign_twice] at heval
  have hv := heval c hc
  rw [hD.same (available _ _)] at hv
  exact hv.transport (hL.2.2 η he).symm

theorem Evaluate.five_step (hD : Evaluate D w) (hf : Good ({a}ᶜ) f) (ha : W.Entry a)
    (h : Scale r) (b : Signs) (hm : 1 ≤ count b) (hu : count b ≤ 4) (s : Bool) (i : Fin 5) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ c, At ({a}ᶜ) (W.five r (assign w x b) (eventTime r s i - window L)) c →
      (selected r b (eventTime r s i) →
        At ({a}ᶜ) (W.five r (assign w x b) (eventTime r s i + window L)) (op D (count b) c)) ∧
      (¬selected r b (eventTime r s i) →
        At ({a}ᶜ) (W.five r (assign w x b) (eventTime r s i + window L)) (op D (count b-1) c)) := by
  obtain ⟨k,j,hk,hj,hb⟩ := ordinary_choice b hm hu s i
  obtain ⟨h1,h2⟩ := sign_pair b i j hb
  simp_rw [selected_at h b s i,high]
  rcases (TestSpheres.fifth_ne h.pos s i).lt_or_gt with hn|hp
  · filter_upwards [hD.five_interior hf ha h s i b hk hj hb hn] with L he c hc
    have hv := he c hc
    rw [h2] at hv
    cases hbi : b i <;> simp [hbi,hn,not_lt.mpr hn.le] at hv ⊢ <;> exact hv
  · filter_upwards [hD.five_exterior hf ha h s i b hp] with L he c hc
    have hv := he c hc
    rw [h1] at hv
    cases hbi : b i <;> simp [hbi,hp,not_lt.mpr hp.le] at hv ⊢ <;> exact hv

end SphereQ.Insertion
