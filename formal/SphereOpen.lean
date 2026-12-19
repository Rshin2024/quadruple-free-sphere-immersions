import SmoothSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Openness of quadruple avoidance for immersed spheres

We treat arbitrary families of smooth maps with jointly continuous
values and first spatial derivatives in each source chart. Neither
parameter compactness nor differentiability in the parameter is needed.
-/

noncomputable section
open Set Filter Function Metric
open scoped Manifold ContDiff Topology
namespace SphereQ

abbrev Viewed (g : Surface) (x : S) := g.rep x

variable {T : Type*} [TopologicalSpace T] {t : T} {g : T → Surface} {u : U}

structure FirstOrder (g : T → Surface) : Prop where
  value : Continuous (fun z : T × S => (g z.1).map z.2)
  deriv : ∀ x, Continuous (fun z : T × P => fderiv ℝ ((g z.1).rep x) z.2)

theorem firstOrder_of_continuous (hc : Continuous g) : FirstOrder g :=
  ⟨Surface.eval.comp ((hc.comp continuous_fst).prodMk continuous_snd),
    fun x => (Surface.deriv_eval x).comp
      ((hc.comp continuous_fst).prodMk continuous_snd)⟩

theorem derivative_on_chart (f : Surface) (x : S) (y : S) (hy : y ∈ (chartAt P x).source)
    (hinj : Injective (fderiv ℝ (f.rep x) (chartAt P x y))) :
    Injective (mvfderiv (𝓡 2) f.map y) := by
  let k := chartAt P x
  have hch : k.MDifferentiable (𝓡 2) (𝓡 2) := mdifferentiable_chart x
  have hg : MDifferentiableAt 𝓘(ℝ,P) 𝓘(ℝ,Y) (f.rep x) (k y) :=
    ((f.rep_smooth x).differentiable (by simp) _).mdifferentiableAt
  have heq : f.map =ᶠ[𝓝 y] (f.rep x ∘ k) := by
    filter_upwards [k.open_source.mem_nhds hy] with z hz
    exact congrArg f.map (k.left_inv hz).symm
  change Injective (mfderiv (𝓡 2) 𝓘(ℝ,Y) f.map y)
  rw [heq.mfderiv_eq,mfderiv_comp y hg (hch.mdifferentiableAt hy),mfderiv_eq_fderiv]
  exact hinj.comp (hch.mfderiv_injective hy)

theorem uniform_eventual {K : Type*} [TopologicalSpace K] [CompactSpace K] {q : T → K → Prop}
    (h : ∀ x, ∀ᶠ z in 𝓝 (t,x), q z.1 z.2) : ∀ᶠ s in 𝓝 t, ∀ x, q s x := by
  have u := (isCompact_univ (X:=K)).eventually_forall_of_forall_eventually
    (P:=q) (x₀:=t) fun y _ => h y
  exact u.mono fun _ a x => a x (mem_univ _)

theorem FirstOrder.imm (h : FirstOrder g) (h0 : Imm (g t).map) :
    ∀ᶠ s in 𝓝 t, Imm (g s).map := by
  suffices ∀ᶠ s in 𝓝 t, ∀ x, Injective (mvfderiv (𝓡 2) (g s).map x) from
    this.mono fun _ hi => ⟨(g _).smooth,hi⟩
  apply uniform_eventual
  intro x
  let k := chartAt P x
  have hm : x ∈ k.source := mem_chart_source _ _
  have hc : ContinuousAt (fun z : T × S => (z.1,k z.2)) (t,x) :=
    continuousAt_fst.prodMk ((k.continuousAt hm).comp (f:=Prod.snd) continuousAt_snd)
  have hd := ((h.deriv x).continuousAt.comp hc)
  have hI : Injective (fderiv ℝ ((g t).rep x) (k x)) :=
    (inj_iff _ _ (h0.1 x)).mp (h0.2 x)
  filter_upwards [hd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hI),
    (continuous_snd.continuousAt (x:=(t,x))).eventually
      (k.open_source.mem_nhds hm)] with z hz hp
  exact derivative_on_chart (g z.1) x z.2 hp hz

theorem stable_inj {A : P →L[ℝ] Y} (ha : Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : P → Y) (y : P) (r : ℝ), Differentiable ℝ F →
      (∀ p ∈ ball y r, ‖fderiv ℝ F p - A‖ ≤ c) → InjOn F (ball y r) := by
  obtain ⟨K,hK,hb⟩ := A.toLinearMap.injective_iff_antilipschitz.mp ha
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  let c := (2*(K:ℝ))⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro F p r hf bound x hx y hy heq
  have H := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜:=ℝ) (f:=F) (φ:=A) (fun p _ => hf p) bound hx hy
  rw [heq,sub_self,zero_sub,norm_neg] at H
  have hl : dist y x ≤ (K:ℝ)*dist (A y) (A x) := hb.le_mul_dist y x
  rw [dist_eq_norm,dist_eq_norm,← A.map_sub] at hl
  have hkc : (K:ℝ)*c = 1/2 := by unfold c; field_simp
  have hj := hl.trans (mul_le_mul_of_nonneg_left H hk.le)
  rw [← mul_assoc,hkc] at hj
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)] : ‖y - x‖ = 0))).symm

theorem metric_product_bound
    {L : Type*} [NormedAddCommGroup L] {d : T × P → L} (hd : Continuous d)
    (t : T) (q : P) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t, ∀ y ∈ ball q r, ‖d (s,y) - d (t,q)‖ ≤ c := by
  have hb : d ⁻¹' ball (d (t,q)) c ∈ 𝓝 (t,q) :=
    (hd.continuousAt (x:=(t,q))).preimage_mem_nhds (ball_mem_nhds _ hc)
  obtain ⟨J,hJ,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r,hr,?_⟩
  filter_upwards [hJ] with s hs
  intro p hp
  have hh : d (s,p) ∈ ball (d (t,q)) c :=
    hsub (show (s,p) ∈ J ×ˢ B from ⟨hs,hsmall hp⟩)
  exact le_of_lt (by rwa [mem_ball,dist_eq_norm] at hh)

theorem chart_patch {f : T → P → Y} {q : P}
    (hd : ∀ t, Differentiable ℝ (f t))
    (hdc : Continuous (fun z : T × P => fderiv ℝ (f z.1) z.2))
    (hinj : Injective (fderiv ℝ (f t) q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t, InjOn (f s) (ball q r) := by
  obtain ⟨c,hc,hstab⟩ := stable_inj hinj
  obtain ⟨r,hr,hsub⟩ := metric_product_bound hdc t q hc
  exact ⟨r,hr,hsub.mono fun s hs => hstab (f s) q r (hd s) hs⟩

theorem FirstOrder.patch (h : FirstOrder g) (h0 : Imm (g t).map) (x : S) :
    ∃ B ∈ 𝓝 x, ∀ᶠ s in 𝓝 t, InjOn (g s).map B := by
  let k := chartAt P x
  have ha : Injective (fderiv ℝ ((g t).rep x) (k x)) := (inj_iff _ _ (h0.1 x)).mp (h0.2 x)
  obtain ⟨r,hr,hc⟩ := chart_patch (f:=fun s => (g s).rep x) (t:=t) (q:=k x)
    (fun s => ((g s).rep_smooth x).differentiable (by simp)) (h.deriv x) ha
  have hm : x ∈ k.source := mem_chart_source P x
  have mem : k ⁻¹' ball (k x) r ∈ 𝓝 x :=
    (k.continuousAt hm).preimage_mem_nhds (ball_mem_nhds _ hr)
  refine ⟨k.source ∩ k ⁻¹' ball (k x) r,inter_mem (k.open_source.mem_nhds hm) mem,?_⟩
  filter_upwards [hc] with s hinj
  intro y hy z hz heq
  apply k.injOn hy.1 hz.1
  apply hinj (show k y ∈ ball (k x) r from hy.2) (show k z ∈ ball (k x) r from hz.2)
  change (g s).map (k.symm (k y)) = (g s).map (k.symm (k z))
  rw [k.left_inv hy.1,k.left_inv hz.1,heq]

theorem FirstOrder.free (h : FirstOrder g) (h0 : Imm (g t).map) (hq : Free (g t).map) :
    ∀ᶠ s in 𝓝 t, Free (g s).map := by
  suffices ∀ᶠ s in 𝓝 t, ∀ p : Fin 4 → S, ∀ y, ¬ Coincidence (g s).map p y from
    this.mono fun _ w y p => w p y
  apply uniform_eventual
  intro p
  let at' := fun (i : Fin 4) (w : T × (Fin 4 → S)) => (g w.1).map (w.2 i)
  have hc (i) : Continuous (at' i) :=
    h.value.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  by_cases hp : Injective p
  · have hne : ∃ i, at' i (t,p) ≠ at' 0 (t,p) := by
      by_contra! hh
      exact hq ((g t).map (p 0)) p ⟨hp,hh⟩
    obtain ⟨i,hi⟩ := hne
    filter_upwards [(((hc i).continuousAt (x:=(t,p))).ne_iff_eventually_ne
      (hc 0).continuousAt).mp hi] with z hz
    rintro y ⟨_,hy⟩
    exact hz ((hy i).trans (hy 0).symm)
  · unfold Injective at hp
    push Not at hp
    obtain ⟨i,j,hij,hne⟩ := hp
    obtain ⟨B,hB,hi⟩ := h.patch h0 (p i)
    have hBj : B ∈ 𝓝 (p j) := hij ▸ hB
    have heval (i) : Continuous (fun w : T × (Fin 4 → S) => w.2 i) :=
      (continuous_apply i).comp continuous_snd
    filter_upwards [(continuous_fst.continuousAt (x:=(t,p))).eventually hi,
      ((heval i).continuousAt (x:=(t,p))).preimage_mem_nhds hB,
      ((heval j).continuousAt (x:=(t,p))).preimage_mem_nhds hBj] with z hz hx hy
    rintro y ⟨hinj,heq⟩
    exact hne (hinj (hz hx hy ((heq i).trans (heq j).symm)))

theorem FirstOrder.good (h : FirstOrder g) (hu : IsOpen u) (h0 : Good u (g t).map) :
    ∀ᶠ s in 𝓝 t, Good u (g s).map := by
  have hb : ∀ᶠ s in 𝓝 t, ∀ x, (g s).map x ∈ u := by
    apply uniform_eventual
    intro x
    exact (h.value.continuousAt (x:=(t,x))).preimage_mem_nhds (hu.mem_nhds (h0.inside x))
  filter_upwards [h.imm h0.imm,h.free h0.imm h0.free,hb] with s hs hq hb'
  exact ⟨hs,hq,hb'⟩

def admissible (u : U) : Set Surface := {f | Good u f.map}

theorem open_admissible (hu : IsOpen u) : IsOpen (admissible u) :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    (firstOrder_of_continuous (continuous_id (X:=Surface))).good hu h

end SphereQ
end
#print axioms SphereQ.open_admissible
