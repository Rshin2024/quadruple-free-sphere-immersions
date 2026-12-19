import LiftLines
import SmoothSpace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Gluing lifts over the two hemispheres

The contraction of a hemisphere is taken in its stereographic chart.
On the equator the two continuous unit lifts can differ by only one
constant sign. This gives a continuous global lift, hence a smooth one.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SphereQ.Lifting

def pole : S := ⟨EuclideanSpace.single 0 1, by simp⟩
def north := {x : S | 0 ≤ x.val 0}
def south := {x : S | x.val 0 ≤ 0}

theorem height_continuous : Continuous (fun x : S => x.val 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val

theorem north_closed : IsClosed north := isClosed_le continuous_const height_continuous
theorem south_closed : IsClosed south := isClosed_le height_continuous continuous_const

theorem cover : north ∪ south = univ :=
  eq_univ_of_forall fun x => le_total 0 (x.val 0)

theorem chart_source (x : S) : (chartAt P x).source = {-x}ᶜ := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_source (-x)

theorem north_subset : north ⊆ (chartAt P pole).source := by
  rw [chart_source]
  rintro x hx h
  have he : x = -pole := h
  change 0 ≤ x.val 0 at hx
  rw [he] at hx
  norm_num [pole] at hx

theorem south_subset : south ⊆ (chartAt P (-pole)).source := by
  rw [chart_source,neg_neg]
  rintro x hx h
  have he : x = pole := h
  change x.val 0 ≤ 0 at hx
  rw [he] at hx
  norm_num [pole] at hx

def inclusion : P →ₗᵢ[ℝ] V where
  toFun p := WithLp.toLp 2 ![0,p 0,p 1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]

def equator (p : ↥(sphere (0 : P) 1)) : S :=
  ⟨inclusion p.val, by rw [mem_sphere,dist_zero_right,inclusion.norm_map,norm_eq_of_mem_sphere]⟩

theorem equator_range : range equator = north ∩ south := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨le_refl (0 : ℝ),le_refl (0 : ℝ)⟩
  · rintro ⟨hn,hs⟩
    have hx : x.val 0 = 0 := le_antisymm hs hn
    let p : P := WithLp.toLp 2 ![x.val 1,x.val 2]
    have he : inclusion p = x.val := by
      ext i
      fin_cases i
      · exact hx.symm
      · rfl
      · rfl
    have hp : p ∈ sphere (0 : P) 1 := by
      rw [mem_sphere,dist_zero_right,← inclusion.norm_map,he,norm_eq_of_mem_sphere]
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩

theorem equator_connected : IsPreconnected (north ∩ south) := by
  have hr : 1 < Module.rank ℝ P := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace ↥(sphere (0 : P) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr _ _)
  have hc : Continuous equator :=
    (inclusion.continuous.comp continuous_subtype_val).subtype_mk _
  rw [← equator_range]
  exact isPreconnected_range hc

variable {A : S → LineMap}

theorem on_cap (h : ∀ x, SpinLines (A x)) (hc : Continuous A)
    {K : Set S} (hK : IsCompact K) {c : S} (hsub : K ⊆ (chartAt P c).source) :
    HasLiftOn A K := by
  let F := fun (t : ℝ) (x : S) => A (param c (t • chartAt P c x))
  have hF (t : ℝ) (x : S) (hx : x ∈ K) : ContinuousAt (uncurry F) (t,x) := by
    have hp : ContinuousAt (fun z : ℝ × S => chartAt P c z.2) (t,x) :=
      ((chartAt P c).continuousAt (hsub hx)).comp (f := Prod.snd) continuousAt_snd
    exact (hc.comp (param_smooth c).continuous).continuousAt.comp
      (f := fun z : ℝ × S => z.1 • chartAt P c z.2) (continuousAt_fst.smul hp)
  obtain ⟨v,hv⟩ := (h (param c 0)).1
  have h0 : HasLiftOn (F 0) K := by
    refine ⟨fun _ => unit (A (param c 0) v),continuousOn_const,?_⟩
    intro x _
    simpa only [F,zero_smul] using unit_on_line hv
  obtain ⟨q,hq,hu⟩ := along_family hK hF (fun _ _ _ => h _) h0
  refine ⟨q,hq,?_⟩
  intro x hx
  have he : F 1 x = A x := by
    unfold F param
    rw [one_smul,(chartAt P c).left_inv (hsub hx)]
  rw [← he]
  exact hu x hx

theorem agree_up_to_sign {K : Set S} (hK : IsPreconnected K) {p q : S → W}
    (hp : ContinuousOn p K) (hq : ContinuousOn q K)
    (hu : ∀ x ∈ K, OnLine (A x) (p x)) (hv : ∀ x ∈ K, OnLine (A x) (q x))
    (h : ∀ x, SpinLines (A x)) : EqOn p q K ∨ EqOn p (-q) K := by
  by_cases he : EqOn p q K
  · exact .inl he
  right
  have hsign (x) (hx : x ∈ K) : p x = q x ∨ p x = -q x :=
    (hu x hx).eq_or_neg (hv x hx) (h x)
  have hne : ∃ x ∈ K, p x ≠ q x := by
    by_contra! hh
    exact he (fun _ hx => hh _ hx)
  obtain ⟨x,hx,hx'⟩ := hne
  have hminus := (hsign x hx).resolve_left hx'
  let g := fun y => ⟪p y,q y⟫
  have hc : ContinuousOn g K := hp.inner hq
  have hm : g x = -1 := by
    unfold g
    rw [hminus,inner_neg_left,real_inner_self_eq_norm_sq,(hv x hx).2]
    norm_num
  intro y hy
  rcases hsign y hy with hplus|hneg
  · have hp' : g y = 1 := by
      unfold g
      rw [hplus,real_inner_self_eq_norm_sq,(hv y hy).2,one_pow]
    obtain ⟨z,hz,hzero⟩ := hK.intermediate_value hx hy hc
      (show (0 : ℝ) ∈ Icc (g x) (g y) by rw [hm,hp']; constructor <;> norm_num)
    unfold g at hzero
    rcases hsign z hz with h₁|h₂
    · rw [h₁,real_inner_self_eq_norm_sq,(hv z hz).2] at hzero
      norm_num at hzero
    · rw [h₂,inner_neg_left,real_inner_self_eq_norm_sq,(hv z hz).2] at hzero
      norm_num at hzero
  · exact hneg

theorem global_unit (h : ∀ x, SpinLines (A x)) (hc : Continuous A) :
    ∃ q : S → W, Continuous q ∧ ∀ x, OnLine (A x) (q x) := by
  classical
  obtain ⟨p,hp,hu⟩ := on_cap h hc north_closed.isCompact north_subset
  obtain ⟨q,hq,hv⟩ := on_cap h hc south_closed.isCompact south_subset
  have match_sign : ∃ r : S → W, ContinuousOn r south ∧
      (∀ x ∈ south, OnLine (A x) (r x)) ∧ EqOn p r (north ∩ south) := by
    rcases agree_up_to_sign equator_connected (hp.mono inter_subset_left)
        (hq.mono inter_subset_right) (fun x hx => hu x hx.1)
        (fun x hx => hv x hx.2) h with he|he
    · exact ⟨q,hq,hv,he⟩
    · exact ⟨-q,hq.neg,fun x hx => (hv x hx).neg,he⟩
  obtain ⟨r,hr,hw,he⟩ := match_sign
  let g := north.piecewise p r
  have h₁ : EqOn g p north := north.piecewise_eqOn _ _
  have h₂ : EqOn g r south := by
    intro x hx
    by_cases hn : x ∈ north
    · exact (h₁ hn).trans (he ⟨hn,hx⟩)
    · exact north.piecewise_eqOn_compl p r hn
  refine ⟨g,?_,?_⟩
  · have hcont := (hp.congr h₁).union_of_isClosed (hr.congr h₂) north_closed south_closed
    rwa [cover,continuousOn_univ] at hcont
  · intro x
    have hx : x ∈ north ∪ south := by rw [cover]; exact mem_univ _
    rcases hx with hn|hs
    · rw [h₁ hn]
      exact hu x hn
    · rw [h₂ hs]
      exact hw x hs

end SphereQ.Lifting

namespace SphereQ
open Lifting

theorem spin_lift (A : S → LineMap) (hs : ContMDiff (𝓡 2) 𝓘(ℝ,LineMap) ∞ A)
    (h : ∀ x, SpinLines (A x)) :
    ∃ q : S → W, ContMDiff (𝓡 2) 𝓘(ℝ,W) ∞ q ∧
      (∀ x, q x ∈ Set.range (A x)) ∧ (∀ x, ‖q x‖ = 1) := by
  obtain ⟨q,hq,hu⟩ := global_unit h hs.continuous
  exact ⟨q,lift_smooth hs h hq hu,fun x => (hu x).1,fun x => (hu x).2⟩

end SphereQ
end
#print axioms SphereQ.spin_lift
