import TestTransverse
import EventChart

/-!
# Source patches for an ordered auxiliary event

The source is the actual disjoint union of the parametrized full
two-spheres. Patches use label components. There is no choice of
parametrization in the fibre argument.
-/

noncomputable section
namespace TestSpheres
open Filter Topology ChartMovie.Crossing
open scoped ContDiff

def orientation (b : Bool) : ℝ := if b then -1 else 1
theorem orientation_sign (b : Bool) : IsSign (orientation b) := by
  cases b <;> simp [orientation,IsSign]

def priorFour (r : ℝ) (s : Bool) (t : ℝ) := fourPath r (-velocity s * t)
def priorFive (r : ℝ) (s : Bool) (i : Fin 5) (t : ℝ) := loop r (eventTime r s i - t)

def firstFour : Fin 4 → Fin 5 := (4 : Fin 5).succAbove

variable {n : ℕ} {g : Fin n → Fin 5} {b : Fin n → Bool} {l : Fin 4 → Fin n}
  {X : Pt} {γ : ℝ → Param} {r : ℝ}

/-- Position the identified event at the space-time origin. -/
def packet (g : Fin n → Fin 5) (b : Fin n → Bool) (γ : ℝ → Param) (X : Pt)
    (t : ℝ) (x : Fin n × SphereQ.S) :=
  roundMap (γ t) (g x.1) (b x.1) x.2 - X

def component (l : Fin 4 → Fin n) (j : Fin 4) : Set (Fin n × SphereQ.S) :=
  {x | x.1 = l j}

def onlyLabels (g : Fin n → Fin 5) (l : Fin 4 → Fin n) (γ : ℝ → Param) (X : Pt) :=
  ∀ᶠ w : World in 𝓝 0, ∀ j, residual (γ w.1) (X + w.2) (z (g j)) = 0 →
    ∃ k, l k = j

theorem component_patches (hl : Function.Injective l) : Patches (component l) := by
  constructor
  · intro i
    exact (isOpen_discrete ({l i} : Set (Fin n))).preimage continuous_fst
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hl (hi.symm.trans hj))

theorem round_hit {p : Param} {i : Fin 5} (h : 0 < radiusSq p (z i)) (b : Bool) (Y : Pt) :
    residual p Y (z i) = 0 ↔ ∃ x, roundMap p i b x = Y := by
  rw [surface_iff h]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨(placement b).symm q,by rw [round_apply,Equiv.apply_symm_apply,hq]⟩
  · rintro ⟨x,hx⟩
    exact ⟨placement b x,hx⟩

theorem packet_continuous (hc : ContDiff ℝ ∞ γ) (hp : ∀ t, positive (γ t))
    (g : Fin n → Fin 5) (b : Fin n → Bool) (X : Pt) :
    Continuous (Function.uncurry (packet g b γ X)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,i,x⟩
  have hr := (round_regular hc (fun t => hp t (g i)) (b i)).1.cont
  have h : Continuous (fun a : ℝ × Fin n × SphereQ.S =>
      roundMap (γ a.1) (g i) (b i) a.2.2 - X) :=
    (hr.comp (continuous_fst.prodMk continuous_snd.snd)).sub continuous_const
  apply h.continuousAt.congr_of_eventuallyEq
  have hi : ∀ᶠ a : ℝ × Fin n × SphereQ.S in 𝓝 (t,i,x), a.2.1 = i :=
    (continuous_snd.fst.tendsto (t,i,x)).eventually
      ((isOpen_discrete ({i} : Set (Fin n))).eventually_mem rfl)
  filter_upwards [hi] with a ha
  simp only [Function.uncurry,packet,ha]

theorem packet_fibres (hp : ∀ t, positive (γ t)) (ho : onlyLabels g l γ X)
    (b : Fin n → Bool) :
    ∀ᶠ w in 𝓝 0, Fibres (packet g b γ X) (component l) w
      (fun k => levels γ 0 X (z ∘ g ∘ l) (orientation ∘ b ∘ l) w k = 0) := by
  filter_upwards [ho] with w hw
  have eq (j : Fin n) (x : SphereQ.S) :
      packet g b γ X w.1 (j,x) = w.2 ↔ roundMap (γ w.1) (g j) (b j) x = X+w.2 := by
    rw [packet,sub_eq_iff_eq_add,add_comm]
  constructor
  · rintro ⟨j,x⟩ hx
    obtain ⟨k,hk⟩ := hw j ((round_hit (hp _ _) (b j) _).mpr ⟨x,(eq j x).mp hx⟩)
    exact ⟨k,hk.symm⟩
  intro k
  constructor
  · simp only [levels,zero_add,Function.comp_apply,mul_eq_zero,
      or_iff_right (orientation_sign _).ne]
    rw [round_hit (hp _ _) (b (l k))]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(l k,x),rfl,(eq _ _).mpr hx⟩
    · rintro ⟨⟨j,x⟩,hj,hx⟩
      change j = l k at hj
      subst j
      exact ⟨x,(eq _ _).mp hx⟩
  · rintro ⟨j,x⟩ hj ⟨m,y⟩ hm hx hy
    change j = l k at hj
    change m = l k at hm
    subst j m
    exact congrArg (Prod.mk (l k)) (round_injective (hp _ _) _
      (((eq _ _).mp hx).trans ((eq _ _).mp hy).symm))

theorem priorFour_smooth (r : ℝ) (s : Bool) : ContDiff ℝ ∞ (priorFour r s) :=
  (four_smooth r).comp (f := fun t => -velocity s * t) (contDiff_const.mul contDiff_id)

theorem priorFive_smooth (r : ℝ) (s : Bool) (i : Fin 5) : ContDiff ℝ ∞ (priorFive r s i) :=
  (loop_smooth r).comp (f := fun t => eventTime r s i - t) (contDiff_const.sub contDiff_id)

theorem Scale.priorFour_zero (h : Scale r) (s : Bool) : priorFour r s 0 = 0 := by
  rw [priorFour,mul_zero,four_middle h.pos (by linarith [h.pos]) (by linarith [h.pos])]
  rfl

theorem Scale.priorFive_zero (h : Scale r) (s : Bool) (i : Fin 5) :
    priorFive r s i 0 = crossing r s i := by
  rw [priorFive,sub_zero,loop_crossing h.pos h.small]

theorem Scale.priorFour_affine (h : Scale r) (s : Bool) :
    affineAt (priorFour r s) 0 (-velocity s) := by
  have ht : Tendsto (fun t => -velocity s * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => -velocity s * t) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (four_germ h.pos)] with t ha
  rw [h.priorFour_zero]
  simpa [priorFour] using ha

theorem Scale.priorFive_affine (h : Scale r) (s : Bool) (i : Fin 5) :
    affineAt (priorFive r s i) 0 (-velocity s) := by
  have ht : Tendsto (fun t => eventTime r s i - t) (𝓝 (0 : ℝ)) (𝓝 (eventTime r s i)) := by
    have hc : Continuous (fun t : ℝ => eventTime r s i - t) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (loop_germ h.pos h.small s i)] with t ha
  rw [h.priorFive_zero,priorFive,ha]
  simp [crossing]

theorem priorFour_only (r : ℝ) (s : Bool) (e : Equiv.Perm (Fin 4)) :
    onlyLabels firstFour e (priorFour r s) 0 := by
  exact Eventually.of_forall fun _ j _ => e.surjective j

theorem Scale.priorFive_only (h : Scale r) (s : Bool) (i : Fin 5)
    (e : Equiv.Perm (Fin 4)) :
    onlyLabels id (i.succAbove ∘ e) (priorFive r s i) (crossingPt r s i) := by
  let f : World → Param × Pt := fun w => (priorFive r s i w.1,crossingPt r s i+w.2)
  have hf : Continuous f :=
    ((priorFive_smooth r s i).continuous.comp continuous_fst).prodMk
      (continuous_const.add continuous_snd)
  have ht : Tendsto f (𝓝 0) (𝓝 (crossing r s i,crossingPt r s i)) := by
    simpa [f,h.priorFive_zero] using hf.tendsto 0
  filter_upwards [ht.eventually (h.fifth_chart s i)] with w hw j hj
  have hn : j ≠ i := by rintro rfl; exact hw hj
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hn
  exact ⟨e.symm k,by simp⟩

theorem four_of_not_noFour {A : Type} {f : A → Pt} {Y : Pt}
    (he : ¬ ChartMovie.Pasting.NoFourAt (fun x => f x - X) Y) :
    fourDistinct f (X + Y) := by
  unfold ChartMovie.Pasting.NoFourAt at he
  push Not at he
  obtain ⟨a,ha,hx⟩ := he
  exact ⟨a,ha,fun k => by rw [add_comm,← sub_eq_iff_eq_add]; exact hx k⟩

theorem Scale.priorFour_unique (h : Scale r) (s : Bool) (b : Fin 4 → Bool) :
    UniqueEvent (packet firstFour b (priorFour r s) 0) := by
  exact Eventually.of_forall fun t Y he => by
    have hd := four_of_not_noFour (X := 0) (f := assembledFour (priorFour r s t) b) he
    obtain ⟨hy,ht⟩ := (h.four_event b _ _).mp hd
    exact ⟨(mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (velocity_ne s)),by simpa using hy⟩

theorem Scale.priorFive_unique (h : Scale r) (s : Bool) (i : Fin 5) (b : Fin 5 → Bool) :
    UniqueEvent (packet id b (priorFive r s i) (crossingPt r s i)) := by
  have ht : Tendsto (fun t => eventTime r s i - t) (𝓝 (0 : ℝ)) (𝓝 (eventTime r s i)) := by
    have hc : Continuous (fun t : ℝ => eventTime r s i - t) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (loop_isolated h.pos h.small s i)] with t hh Y he
  have hd := four_of_not_noFour (X := crossingPt r s i)
    (f := assembledFive (priorFive r s i t) b) he
  obtain ⟨j,hj⟩ := (fiveMap_iff (h.loop_ready _).positive).mp ((oriented_five _ _ _).mp hd)
  obtain ⟨hu,_,hy⟩ := hh j _ hj
  exact ⟨by linarith,add_left_cancel (hy.trans (add_zero _).symm)⟩

end TestSpheres
