import LobesPair

/-!
# Confining fourfold events to the common moving cap

Use the same polynomial perturbation on both paths. A small perturbation
of each frozen sphere remains fourfold-free. The quantitative axial gap
prevents any fibre meeting the lower hemisphere from also reaching the
moving part of the cap. These two properties persist through the common
time tilt.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology Function
open GP (vary tilted Coeff Tilt Safe)
open scoped ContDiff Manifold

def Concentrated (A : Movie) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ p Y, Coincidence (A t) p Y → ∀ x, A t x = Y → 0 < lat x

def Matched (A B : Movie) : Prop := ∀ t x, 0 < lat x → A t x = B t x

variable {F G : Map} {A B : Movie} {t : ℝ} {p : Fin 4 → S} {Z : Y}

theorem stable_constant (h : Good univ F) :
    ∀ᶠ C : Coeff in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1, Free (vary (fun _ => F) C t) := by
  have hs : Smooth (fun _ => F) := h.imm.1.comp contMDiff_snd
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  apply (GP.vary_first hs).free (t := (0,t))
  · change Imm (vary (fun _ => F) 0 t)
    rw [GP.vary_zero]
    exact h.imm
  change Free (vary (fun _ => F) 0 t)
  rw [GP.vary_zero]
  exact h.free

theorem distance_first {Y Z : SphereQ.Y} (h : dist Y Z < (1:ℝ)/512) :
    |Y.1 - Z.1| < 1/512 := by
  rw [dist_eq_norm,Prod.norm_def] at h
  have hh := (lt_of_le_of_lt (le_max_left _ _) h)
  rwa [Prod.fst_sub,Real.norm_eq_abs] at hh

theorem CapPath.concentrated (h : CapPath F G A) (hf : Good univ F) :
    ∀ᶠ C : Coeff in 𝓝 0, Concentrated (vary A C) := by
  filter_upwards [stable_constant hf,GP.small_polynomial h.regular.1
    (show (0:ℝ) < 1/512 by norm_num)] with C hconst hclose t ht p Y hp x hx
  by_contra! hn
  have hlow : 0 ≤ (A t x).1 := by rw [h.fixed t x (by linarith)]; exact h.lower x hn
  have h1 := (abs_lt.mp (distance_first (hclose t x))).1
  rw [hx] at h1
  apply hconst t ht Y p
  refine ⟨hp.1,fun i => ?_⟩
  have he : lat (p i) ≤ 1/16 := by
    by_contra! hne
    have h2 := (abs_lt.mp (distance_first (hclose t (p i)))).2
    rw [hp.2] at h2
    linarith [h.upper t (p i) hne.le]
  have hh := hp.2 i
  unfold vary at hh
  rw [h.fixed t _ he] at hh
  exact hh

theorem Matched.symm (h : Matched A B) : Matched B A := fun t x hx => (h t x hx).symm

theorem Matched.polynomial (h : Matched A B) (C : Coeff) :
    Matched (vary A C) (vary B C) := by
  intro t x hx
  rw [vary,vary,h t x hx]

theorem Matched.tilt (h : Matched A B) (b : Tilt) :
    Matched (tilted A b) (tilted B b) := by
  intro t x hx
  have he : GP.track A b x = GP.track B b x := by
    funext s
    rw [GP.track,GP.track,h s x hx]
  rw [tilted,tilted,GP.oldTime,GP.oldTime,he,h _ _ hx]

theorem Concentrated.tilt (h : Concentrated A) (hs : Smooth A) {b : Tilt} (hb : Safe A b) :
    Concentrated (tilted A b) := by
  intro t ht p Y hp x hx
  obtain ⟨s,hst,_,hs',he⟩ := hb.original_fibre hs ht hp
  exact h s hst p Y hs' x ((he x).mp hx)

theorem Matched.coincidence (h : Matched A B) (hc : Concentrated A)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : Coincidence (A t) p Z) : Coincidence (B t) p Z :=
  ⟨hp.1,fun i => (h t (p i) (hc t ht p Z hp _ (hp.2 i))).symm.trans (hp.2 i)⟩

theorem Matched.times (h : Matched A B) (ha : Concentrated A) (hb : Concentrated B) :
    SphereQ.times A 0 1 = SphereQ.times B 0 1 := by
  ext t
  simp only [SphereQ.times,mem_inter_iff,singular,Set.mem_ofPred_eq]
  refine and_congr_right fun ht => not_congr ?_
  exact ⟨fun hA Z p hp => hA Z p (h.symm.coincidence hb ht hp),
    fun hB Z p hp => hB Z p (h.coincidence ha ht hp)⟩

end SphereQ.Lobes
