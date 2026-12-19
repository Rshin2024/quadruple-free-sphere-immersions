import Mathlib.Data.Fin.SuccPred
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform separation for moving thin tubes

Here the old source and the disjoint union of the axis intervals are compact
metric spaces. The target can be any metric space. All incidences are tested
at the same time. Neither an old double locus nor old quadruples are excluded.

The three incidence hypotheses concern the *axes*. The compactness argument
transfers them to new maps, even with arbitrary sets of tube parameters.
The second part obtains the two parameter gaps from open charts, then treats
arbitrary positive tapers. Local injectivity can be supplied directly or
deduced from injective strict derivatives in finite-dimensional charts.
The construction of the smooth routing homotopy, relative transversality,
and the protected caps and feet are outside this file.
-/

noncomputable section
open Set Metric Function
namespace Routing

section Counting

variable {B U Y : Type*}

/-- Each field excludes a different incidence. A single axis may run on an
old double curve, and two axes may cross away from the background. -/
structure Compatible (b : B → Y) (g : U → Y) : Prop where
  one : ∀ u x y z, x ≠ y → x ≠ z → y ≠ z →
    b x = g u → b y = g u → b z = g u → False
  two : ∀ u v x, u ≠ v → g v = g u → b x = g u → False
  three : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → g v = g u → g w = g u → False

/-- At least four distinct preimages of a specified value. -/
def FourAt {X : Type*} (f : X → Y) (y : Y) : Prop :=
  ∃ p : Fin 4 → X, Injective p ∧ ∀ i, f (p i) = y

variable {b : B → Y} {g : U → Y}

private theorem Compatible.no_three_more (h : Compatible b g) (u : U) (a c d : B ⊕ U)
    (ha : Sum.inr u ≠ a) (hc : Sum.inr u ≠ c) (hd : Sum.inr u ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (ea : Sum.elim b g a = g u) (ec : Sum.elim b g c = g u)
    (ed : Sum.elim b g d = g u) : False := by
  cases a <;> cases c <;> cases d <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inr.injEq, Sum.inl.injEq] at *
  · exact h.one _ _ _ _ hac had hcd ea ec ed
  · exact h.two _ _ _ hd ed ea
  · exact h.two _ _ _ hc ec ea
  · exact h.two _ _ _ hc ec ea
  · exact h.two _ _ _ ha ea ec
  · exact h.two _ _ _ ha ea ec
  · exact h.two _ _ _ ha ea ed
  · exact h.three _ _ _ ha hc hac ea ec

/-- Every member of every four-tuple must be old, including at an old
quadruple value. This is stronger than equality of the sets of such values. -/
theorem Compatible.all_old (h : Compatible b g) {y : Y} {p : Fin 4 → B ⊕ U}
    (hp : Injective p) (hy : ∀ i, Sum.elim b g (p i) = y) (i : Fin 4) :
    ∃ x, p i = Sum.inl x := by
  cases e : p i with
  | inl x => exact ⟨x,rfl⟩
  | inr u =>
    have hq : Injective (p ∘ i.succAbove) := hp.comp Fin.succAbove_right_injective
    have hu (j : Fin 3) : Sum.inr u ≠ p (i.succAbove j) :=
      e ▸ hp.ne (i.ne_succAbove j)
    have eu : g u = y := by simpa only [e, Sum.elim_inr] using hy i
    have hv (j : Fin 3) : Sum.elim b g (p (i.succAbove j)) = g u :=
      (hy _).trans eu.symm
    exact (h.no_three_more u _ _ _ (hu 0) (hu 1) (hu 2)
      (hq.ne (by decide : (0 : Fin 3) ≠ 1)) (hq.ne (by decide : (0 : Fin 3) ≠ 2))
      (hq.ne (by decide : (1 : Fin 3) ≠ 2)) (hv 0) (hv 1) (hv 2)).elim

theorem Compatible.four_iff (h : Compatible b g) (y : Y) :
    FourAt (Sum.elim b g) y ↔ FourAt b y := by
  constructor
  · rintro ⟨p,hp,hy⟩
    choose q hq using h.all_old hp hy
    refine ⟨q, ?_, fun i => ?_⟩
    · intro i j e
      apply hp
      rw [hq, hq, e]
    · simpa only [hq, Sum.elim_inl] using hy i
  · rintro ⟨p,hp,hy⟩
    exact ⟨Sum.inl ∘ p, Sum.inl_injective.comp hp, hy⟩

/-- Deleting old foot disks or restricting tube parameters preserves the
exclusions. The old quadruples that remain are counted on the restriction. -/
theorem Compatible.restrict (h : Compatible b g) {B' U' : Type*}
    {i : B' → B} {j : U' → U} (hi : Injective i) (hj : Injective j) :
    Compatible (b ∘ i) (g ∘ j) where
  one u x y z xy xz yz := h.one (j u) (i x) (i y) (i z) (hi.ne xy) (hi.ne xz) (hi.ne yz)
  two u v x uv := h.two (j u) (j v) (i x) (hj.ne uv)
  three u v w uv uw vw := h.three (j u) (j v) (j w) (hj.ne uv) (hj.ne uw) (hj.ne vw)

/-- On a glued source, the representation by old and tube parameters is
only required on the fibre under consideration. In particular this applies
outside protected neighborhoods, with a seam counted just once. -/
theorem Compatible.outside {X : Type*} (h : Compatible b g)
    {F : X → Y} {y : Y} (code : {x // F x = y} → B ⊕ U)
    (hi : Injective code) (he : ∀ x, Sum.elim b g (code x) = y) :
    FourAt F y → FourAt b y := by
  rintro ⟨p,hp,hy⟩
  let q (i : Fin 4) : {x // F x = y} := ⟨p i,hy i⟩
  have hq : Injective q := fun _ _ e => hp (congrArg Subtype.val e)
  exact (h.four_iff y).mp ⟨code ∘ q, hi.comp hq, fun i => he (q i)⟩

end Counting

section Separation

variable {Y : Type*} [MetricSpace Y]

/-- On a closed family of configurations, use the maximum of the three
distances from the first value. A positive minimum excludes even approximate
common values. Repeating the last map gives the three-value version. -/
private theorem gap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set X} (hS : IsClosed S)
    {f g h k : X → Y} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k)
    (avoids : ∀ p ∈ S, g p = f p → h p = f p → k p = f p → False) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ∀ y : Y, dist y (f p) < ε →
      dist y (g p) < ε → dist y (h p) < ε → dist y (k p) < ε → False := by
  let D (p : X) := max (dist (g p) (f p)) (max (dist (h p) (f p)) (dist (k p) (f p)))
  have hd : Continuous D := (hg.dist hf).max ((hh.dist hf).max (hk.dist hf))
  have hpos (p : X) (hp : p ∈ S) : 0 < D p := by
    by_contra! hn
    obtain ⟨hg',hh',hk'⟩ := (show dist (g p) (f p) ≤ 0 ∧ dist (h p) (f p) ≤ 0 ∧
        dist (k p) (f p) ≤ 0 by simpa only [D, max_le_iff] using hn)
    exact avoids p hp (dist_le_zero.mp hg') (dist_le_zero.mp hh') (dist_le_zero.mp hk')
  obtain ⟨r,hr,lower⟩ := hS.isCompact.exists_forall_le' hd.continuousOn hpos
  refine ⟨r/2, half_pos hr, ?_⟩
  intro p hp y hy hg' hh' hk'
  have near (z : Y) (hz : dist y z < r/2) : dist z (f p) < r := by
    exact (dist_triangle_left z (f p) y).trans_lt ((add_lt_add hz hy).trans_eq (add_halves r))
  exact (lower p hp).not_gt (max_lt (near _ hg') (max_lt (near _ hh') (near _ hk')))

private theorem apart {X : Type*} [MetricSpace X] {d : ℝ} (hd : 0 < d)
    {x y : X} (h : d ≤ dist x y) : x ≠ y :=
  dist_pos.mp (hd.trans_le h)

private theorem closedTriple {X A : Type*} [TopologicalSpace X] [MetricSpace A]
    (d : ℝ) {x y z : X → A} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    IsClosed {p | d ≤ dist (x p) (y p) ∧ d ≤ dist (x p) (z p) ∧ d ≤ dist (y p) (z p)} :=
  (isClosed_le continuous_const (hx.dist hy)).inter
    ((isClosed_le continuous_const (hx.dist hz)).inter (isClosed_le continuous_const (hy.dist hz)))

/-- Distinct preimages of the same point project at least `d` apart.
For the old background the projection can simply be the identity. -/
def Separated {X A : Type*} [MetricSpace A] (d : ℝ) (p : X → A) (g : X → Y) : Prop :=
  ∀ x y, x ≠ y → g x = g y → d ≤ dist (p x) (p y)

variable {T O C : Type*} [TopologicalSpace T] [MetricSpace O] [MetricSpace C]
  [CompactSpace T] [CompactSpace O] [CompactSpace C]
  {f : T → O → Y} {a : T → C → Y}

/-- One bound for all times, projected sources and maps, given the two
parameter gaps. Even the background may be perturbed subject to its own
gap. There is no parameter-distance condition between the two sources. -/
theorem uniform_separation
    (hf : Continuous (fun p : T × O => f p.1 p.2))
    (ha : Continuous (fun p : T × C => a p.1 p.2))
    (gp : ∀ t, Compatible (f t) (a t))
    {δ₀ δ₁ : ℝ} (ho : 0 < δ₀) (hc : 0 < δ₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : T) {B U : Type*} (p : B → O) (q : U → C)
        (b : B → Y) (g : U → Y),
      Separated δ₀ p b → Separated δ₁ q g →
      (∀ x, dist (b x) (f t (p x)) < ε) → (∀ u, dist (g u) (a t (q u)) < ε) →
      Compatible b g := by
  -- Closed configurations: one axis and three separated old parameters.
  have S₁ : IsClosed {p : T × C × O × O × O |
      δ₀ ≤ dist p.2.2.1 p.2.2.2.1 ∧ δ₀ ≤ dist p.2.2.1 p.2.2.2.2 ∧
      δ₀ ≤ dist p.2.2.2.1 p.2.2.2.2} :=
    closedTriple δ₀ continuous_snd.snd.fst continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd
  obtain ⟨r₁,hr₁,H₁⟩ := gap S₁
    (ha.comp (continuous_fst.prodMk continuous_snd.fst))
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.fst))
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.snd.fst))
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.snd.snd))
    (fun p hp => (gp p.1).one p.2.1 _ _ _ (apart ho hp.1) (apart ho hp.2.1) (apart ho hp.2.2))
  -- Two separated axes and even one old parameter.
  have S₂ : IsClosed {p : T × C × C × O | δ₁ ≤ dist p.2.1 p.2.2.1} :=
    isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd.fst)
  obtain ⟨r₂,hr₂,H₂⟩ := gap S₂
    (ha.comp (continuous_fst.prodMk continuous_snd.fst))
    (ha.comp (continuous_fst.prodMk continuous_snd.snd.fst))
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.snd))
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.snd))
    (fun p hp e k _ => (gp p.1).two _ _ _ (apart hc hp) e k)
  -- Three separated axes, irrespective of the old map.
  have S₃ : IsClosed {p : T × C × C × C |
      δ₁ ≤ dist p.2.1 p.2.2.1 ∧ δ₁ ≤ dist p.2.1 p.2.2.2 ∧ δ₁ ≤ dist p.2.2.1 p.2.2.2} :=
    closedTriple δ₁ continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
  obtain ⟨r₃,hr₃,H₃⟩ := gap S₃
    (ha.comp (continuous_fst.prodMk continuous_snd.fst))
    (ha.comp (continuous_fst.prodMk continuous_snd.snd.fst))
    (ha.comp (continuous_fst.prodMk continuous_snd.snd.snd))
    (ha.comp (continuous_fst.prodMk continuous_snd.snd.snd))
    (fun p hp e k _ => (gp p.1).three _ _ _ (apart hc hp.1) (apart hc hp.2.1)
      (apart hc hp.2.2) e k)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro t B U p q b g hb hg nb ng
  have old (x : B) {u : U} (e : b x = g u) := lt_min_iff.mp (e ▸ nb x :
      dist (g u) (f t (p x)) < min r₁ (min r₂ r₃))
  have tube (v : U) {u : U} (e : g v = g u) := lt_min_iff.mp (e ▸ ng v :
      dist (g u) (a t (q v)) < min r₁ (min r₂ r₃))
  constructor
  · intro u x y z hxy hxz hyz ex ey ez
    exact H₁ (t,q u,p x,p y,p z)
      ⟨hb _ _ hxy (ex.trans ey.symm), hb _ _ hxz (ex.trans ez.symm), hb _ _ hyz (ey.trans ez.symm)⟩
      (g u) (tube u rfl).1 (old x ex).1 (old y ey).1 (old z ez).1
  · intro u v x huv ev ex
    have hx := (lt_min_iff.mp (old x ex).2).1
    exact H₂ (t,q u,q v,p x) (hg u v huv ev.symm)
      (g u) (lt_min_iff.mp (tube u rfl).2).1 (lt_min_iff.mp (tube v ev).2).1 hx hx
  · intro u v w huv huw hvw ev ew
    have hw := (lt_min_iff.mp (tube w ew).2).2
    exact H₃ (t,q u,q v,q w)
      ⟨hg _ _ huv ev.symm, hg _ _ huw ew.symm, hg _ _ hvw (ev.trans ew.symm)⟩
      (g u) (lt_min_iff.mp (tube u rfl).2).2 (lt_min_iff.mp (tube v ev).2).2 hw hw

end Separation

section Charts

variable {T X C E Y : Type*} [MetricSpace T] [MetricSpace X] [MetricSpace C]
    [MetricSpace E]

/-- Pointwise space-time charts, with no prescribed uniform size. They are
needed only on the indicated part of the source. -/
def ChartsNear (f : T → X → Y) (S : Set X) : Prop :=
  ∀ t x, x ∈ S → ∃ U : Set (T × X), IsOpen U ∧ (t,x) ∈ U ∧
    InjOn (fun p => (p.1, f p.1 p.2)) U

/-- The zero section for a distinguished transverse parameter `e`. -/
def sectionAt (C : Type*) (e : E) : Set (C × E) := range fun c => (c,e)

section Differential

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]

/-- At an injective derivative, strict differentiability gives a chart.
The derivative need not be surjective, as for the old immersed surface. -/
private theorem open_chart {G : V → W} {D : V →L[ℝ] W} {z : V}
    (h : HasStrictFDerivAt G D z) (hd : Injective D) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn G U := by
  obtain ⟨K,hK,H⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hd
  obtain ⟨U,hU,ha⟩ := h.approximates_deriv_on_nhds (Or.inr (half_pos (inv_pos.mpr hK)))
  have lower : AntilipschitzWith K (U.domRestrict D) := H.domRestrict U
  have hi : InjOn G U := injOn_iff_injective.mpr
    (lower.add_sub_lipschitzWith (g := U.domRestrict G) ha.lipschitz_sub
      (NNReal.half_lt_self (inv_ne_zero hK.ne'))).injective
  exact ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,hi.mono interior_subset⟩

/-- In local coordinates `φ` on the source, allow an extension `G` to an
ambient vector space. This permits boundary charts at the ends of both
parameter intervals. The target coordinates `ψ` may include projection. -/
theorem ChartsNear.of_derivative {F : T → X → Y} {S : Set X}
    (charts : ∀ t x, x ∈ S → ∃ (U : Set (T × X)) (φ : T × X → V) (ψ : T × Y → W)
      (G : V → W) (D : V →L[ℝ] W),
      IsOpen U ∧ (t,x) ∈ U ∧ ContinuousOn φ U ∧ InjOn φ U ∧
      (∀ p ∈ U, G (φ p) = ψ (p.1,F p.1 p.2)) ∧
      HasStrictFDerivAt G D (φ (t,x)) ∧ Injective D) : ChartsNear F S := by
  intro t x hx
  obtain ⟨U,φ,ψ,G,D,hu,hm,hφ,hi,he,hg,hd⟩ := charts t x hx
  obtain ⟨B,hb,hz,hinj⟩ := open_chart hg hd
  refine ⟨U ∩ φ ⁻¹' B, hφ.isOpen_inter_preimage hu hb, ⟨hm,hz⟩, ?_⟩
  intro p hp q hq e
  apply hi hp.1 hq.1
  apply hinj hp.2 hq.2
  rw [he p hp.1, he q hq.1]
  exact congrArg ψ e

end Differential

/-- The derivative test at a point of the axis. The time coordinate is
preserved. At fixed time the longitudinal tangent has nonzero projection
under `L`, while the transverse frame `M` is injective and killed by `L`.
There is no restriction on the velocity of the moving axis. -/
theorem normal_derivative_injective {A W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : (ℝ × ℝ × A) →L[ℝ] ℝ × W) (v : W) (M : A →L[ℝ] W) (L : W →L[ℝ] ℝ)
    (ht : ∀ z, (D z).1 = z.1) (hs : ∀ s w, (D (0,s,w)).2 = s • v + M w)
    (hv : L v ≠ 0) (hi : Injective M) (hp : ∀ w, L (M w) = 0) : Injective D := by
  suffices ∀ z, D z = 0 → z = 0 by
    intro z z' h
    exact sub_eq_zero.mp (this _ (by rw [map_sub,h,sub_self]))
  rintro ⟨t,s,w⟩ hz
  have ht0 : t = 0 := (ht (t,s,w)).symm.trans (congrArg Prod.fst hz)
  subst t
  have h : s • v + M w = 0 := (hs s w).symm.trans (congrArg Prod.snd hz)
  have hL := congrArg L h
  rw [map_add, map_smul, hp, add_zero, map_zero, smul_eq_mul] at hL
  obtain rfl := (mul_eq_zero.mp hL).resolve_right hv
  rw [zero_smul,zero_add] at h
  have hw : w = 0 := hi (h.trans (map_zero M).symm)
  rw [hw]
  rfl

/-- A moving immersion in source coordinates has injective space-time
derivative as soon as its spatial differential is injective. -/
theorem immersed_differential {A W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × A → W} {D : ℝ × A →L[ℝ] W} {p : ℝ × A}
    (hf : HasStrictFDerivAt f D p) (hi : Injective (fun x => D (0,x))) :
    ∃ B : (ℝ × A) →L[ℝ] ℝ × W,
      HasStrictFDerivAt (fun z => (z.1,f z)) B p ∧ Injective B := by
  refine ⟨_,hasStrictFDerivAt_fst.prodMk hf,?_⟩
  rintro ⟨t,x⟩ ⟨u,y⟩ e
  have ht : t = u := congrArg Prod.fst e
  subst u
  have h : D (t,x) = D (t,y) := congrArg Prod.snd e
  have he : D (0,x) = D (0,y) := by
    apply sub_eq_zero.mp
    rw [← map_sub, show ((0,x) : ℝ × A) - (0,y) = (t,x) - (t,y) by ext <;> simp]
    rw [map_sub,h,sub_self]
  exact Prod.ext rfl (hi he)

/-- Differentiate the full moving normal-coordinate map at zero offset.
Only the value of the frame occurs in the spatial derivative there. -/
theorem normal_differential {A W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : ℝ × ℝ → W} {M : ℝ × ℝ → (A →L[ℝ] W)}
    {D : (ℝ × ℝ) →L[ℝ] W} {B : (ℝ × ℝ) →L[ℝ] (A →L[ℝ] W)}
    {t s : ℝ} (ha : HasStrictFDerivAt a D (t,s)) (hm : HasStrictFDerivAt M B (t,s))
    (L : W →L[ℝ] ℝ) (hv : L (D (0,1)) ≠ 0)
    (hi : Injective (M (t,s))) (hp : ∀ w, L (M (t,s) w) = 0) :
    ∃ J : (ℝ × ℝ × A) →L[ℝ] ℝ × W, HasStrictFDerivAt
      (fun z => (z.1,a (z.1,z.2.1) + M (z.1,z.2.1) z.2.2)) J (t,s,0) ∧ Injective J := by
  let z : ℝ × ℝ × A := (t,s,0)
  have ht := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hz := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hts := ht.prodMk hz.fst
  have h := (ha.comp z hts).add ((hm.comp z hts).clm_apply hz.snd)
  refine ⟨_,ht.prodMk h,normal_derivative_injective _ _ _ L (fun _ => rfl) ?_ hv hi hp⟩
  intro r w
  change D (0,r) + (M (t,s) w + B (0,r) 0) = r • D (0,1) + M (t,s) w
  rw [map_zero,add_zero,← map_smul]
  simp

variable [CompactSpace T]

/-- The Lebesgue number is taken on the compact set of chart centers.
The whole source of the chart map need not be compact. -/
theorem ChartsNear.uniform {F : T → X → Y} {S : Set X} (h : ChartsNear F S)
    (hS : IsCompact S) : ∃ r : ℝ, 0 < r ∧ ∀ t x, x ∈ S → InjOn (F t) (ball x r) := by
  let cover := {U : Set (T × X) | IsOpen U ∧ InjOn (fun p => (p.1,F p.1 p.2)) U}
  have hc : (univ : Set T) ×ˢ S ⊆ ⋃₀ cover := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    obtain ⟨U,ho,hm,hi⟩ := h t x hx
    exact mem_sUnion.mpr ⟨U,⟨ho,hi⟩,hm⟩
  obtain ⟨r,hr,hsub⟩ := lebesgue_number_lemma_of_metric_sUnion (isCompact_univ.prod hS)
    (fun _ hu => hu.1) hc
  refine ⟨r,hr,?_⟩
  intro t x hx
  obtain ⟨U,hU,hball⟩ := hsub (t,x) ⟨mem_univ _,hx⟩
  have mem (z : X) (hz : z ∈ ball x r) : (t,z) ∈ U :=
    hball (mem_ball.mpr (max_lt (by simpa only [dist_self] using hr) (mem_ball.mp hz)))
  intro y hy z hz he
  exact congrArg Prod.snd (hU.2 (mem y hy) (mem z hz) (Prod.ext rfl he))

/-- A gap for the unchanged background source. -/
theorem ChartsNear.old_gap [CompactSpace X] {f : T → X → Y} (h : ChartsNear f univ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, Separated r id (f t) := by
  obtain ⟨r,hr,H⟩ := h.uniform isCompact_univ
  refine ⟨r,hr,?_⟩
  intro t x y hxy he
  exact le_of_not_gt fun hn =>
    hxy (H t y (mem_univ _) (mem_ball.mpr hn) (mem_ball_self hr) he)

variable [CompactSpace C] {N : T → C × E → Y} {e : E}

/-- Normal coordinates need only be locally one-to-one at the axis.
Any injectively parametrized subset in the thin part, including a variable
radius surface, inherits a separation bound in the *axis* parameter. -/
theorem ChartsNear.tube_gap (h : ChartsNear N (sectionAt C e)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : T) {U : Type*} (p : U → C × E), Injective p →
      (∀ u, dist (p u).2 e < r) → Separated r (Prod.fst ∘ p) (N t ∘ p) := by
  have hs : IsCompact (sectionAt C e) := isCompact_range (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,H⟩ := h.uniform hs
  refine ⟨r,hr,?_⟩
  intro t U p hp hw x y hxy he
  refine le_of_not_gt fun hn => hxy (hp (H t ((p y).1,e) ⟨_,rfl⟩ ?_ ?_ he))
  · exact mem_ball.mpr (max_lt hn (hw x))
  · exact mem_ball.mpr (max_lt (by simpa only [dist_self] using hr) (hw y))

variable [MetricSpace Y]

/-- Joint continuity along the compact zero section suffices for a
uniform width bound in parameter space, even for nonlinear coordinates. -/
private theorem thin_near
    (hn : Continuous (fun p : T × C × E => N p.1 p.2))
    (e : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t c v, dist v e < r → dist (N t (c,v)) (N t (c,e)) < ε := by
  let S := {p : (T × C) × E | dist (N p.1.1 (p.1.2,p.2)) (N p.1.1 (p.1.2,e)) < ε}
  have hopen : IsOpen S := isOpen_lt
    ((hn.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).dist
      (hn.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const))))
    continuous_const
  have hc : (univ : Set (T × C)) ×ˢ {e} ⊆ S := by
    rintro ⟨⟨t,c⟩,v⟩ ⟨_,hv⟩
    change v = e at hv
    change dist (N t (c,v)) (N t (c,e)) < ε
    rwa [hv,dist_self]
  obtain ⟨A,B,_,hb,hA,hB,hsub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    hopen hc
  obtain ⟨r,hr,hball⟩ := isOpen_iff.mp hb e (hB rfl)
  exact ⟨r,hr,fun t c v hv => hsub (a := ((t,c),v))
    ⟨hA (mem_univ _), hball (mem_ball.mpr hv)⟩⟩

/-- A single radius for every time and every injectively parametrized
subset of the thin coordinate bundle. The forbidden incidences are
assumed only for the central axes. -/
theorem uniform_tubes {O : Type*} [MetricSpace O] [CompactSpace O] {f : T → O → Y}
    (hf : Continuous (fun p : T × O => f p.1 p.2))
    (hn : Continuous (fun p : T × C × E => N p.1 p.2))
    (gp : ∀ t, Compatible (f t) (fun c => N t (c,e)))
    (old : ChartsNear f univ) (tube : ChartsNear N (sectionAt C e)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : T) {U : Type*} (p : U → C × E), Injective p →
      (∀ u, dist (p u).2 e < r) → Compatible (f t) (N t ∘ p) := by
  obtain ⟨d,hd,hdo⟩ := old.old_gap
  obtain ⟨s,hs,hdt⟩ := tube.tube_gap
  have ha : Continuous (fun p : T × C => N p.1 (p.2,e)) :=
    hn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨ε,hε,H⟩ := uniform_separation hf ha gp hd hs
  obtain ⟨ρ,hρ,hnear⟩ := thin_near hn e hε
  refine ⟨min s ρ, lt_min hs hρ, ?_⟩
  intro t U p hp hw
  exact H t id (Prod.fst ∘ p) (f t) (N t ∘ p) (hdo t)
    (hdt t p hp (fun u => (lt_min_iff.mp (hw u)).1))
    (fun x => by simpa only [id_eq,dist_self] using hε)
    (fun u => hnear t _ _ (lt_min_iff.mp (hw u)).2)

end Charts

section Tapers

variable {C E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transverse unit sphere is the angular source. In a plane this is
a circle. Allow the radius even to depend on the angle. -/
def taper (w : C × sphere (0 : E) 1 → ℝ) (p : C × sphere (0 : E) 1) : C × E :=
  (p.1,w p • p.2.val)

theorem taper_radius {w : C × sphere (0 : E) 1 → ℝ} (hw : ∀ p, 0 < w p)
    (p : C × sphere (0 : E) 1) : dist (taper w p).2 0 = w p := by
  change dist (w p • p.2.val) 0 = w p
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hw p).le,
    mem_sphere_zero_iff_norm.mp p.2.property, mul_one]

theorem taper_injective {w : C × sphere (0 : E) 1 → ℝ} (hw : ∀ p, 0 < w p) :
    Injective (taper w) := by
  intro p q he
  have h : w p = w q := by rw [← taper_radius hw p, ← taper_radius hw q, he]
  have hv : w p • p.2.val = w q • q.2.val := congrArg Prod.snd he
  rw [h] at hv
  have hc := congrArg Prod.fst he
  exact Prod.ext hc
    (Subtype.ext (smul_right_injective E (hw q).ne' hv))

variable {T O Y : Type*} [MetricSpace T] [MetricSpace O] [MetricSpace C] [MetricSpace Y]
    [CompactSpace T] [CompactSpace O] [CompactSpace C]
    {f : T → O → Y} {N : T → C × E → Y}

/-- All positive tapers smaller than one common bound work at all times.
No continuity of the taper is needed for counting, and it may be chosen
independently at each time. Smoothness of a geometric movie is separate. -/
theorem uniform_tapers
    (hf : Continuous (fun p : T × O => f p.1 p.2))
    (hn : Continuous (fun p : T × C × E => N p.1 p.2))
    (gp : ∀ t, Compatible (f t) (fun c => N t (c,0)))
    (old : ChartsNear f univ) (tube : ChartsNear N (sectionAt C 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t (w : C × sphere (0 : E) 1 → ℝ), (∀ p, w p ∈ Ioo 0 r) →
      Compatible (f t) (N t ∘ taper w) ∧
      ∀ y, FourAt (Sum.elim (f t) (N t ∘ taper w)) y ↔ FourAt (f t) y := by
  obtain ⟨r,hr,H⟩ := uniform_tubes hf hn gp old tube
  refine ⟨r,hr,?_⟩
  intro t w hw
  have hp (p) := (hw p).1
  have h := H t (taper w) (taper_injective hp) (fun p =>
    (taper_radius hp p).trans_lt (hw p).2)
  exact ⟨h,h.four_iff⟩

end Tapers

/-! ## Test of the uniformity hypothesis

Joint continuity on compact time and local injectivity for each *fixed*
time would not suffice. This elementary model has two old points at the
origin and a single axis there. Its transverse coordinate is a line. At
time t > 0 both ends of the radius-t sphere hit the origin. At t = 0
the map is still locally injective, but its derivative degenerates. Thus
this tests a weakening of the chart condition, not the smooth normal
coordinates of the geometric construction.
-/
namespace SliceTest

abbrev Time := Icc (0 : ℝ) 1
abbrev Pair := sphere (0 : ℝ) 1

def old (_ : Time) (_ : Pair) : ℝ := 0
def coord (t : Time) (p : Unit × ℝ) : ℝ := p.2 * (p.2^2 - t.val^2)

private theorem signs (p : Pair) : p.val = -1 ∨ p.val = 1 := by
  simpa only [Real.sphere_eq_pair 0 (show (0 : ℝ) ≤ 1 by norm_num),
    zero_sub,zero_add,mem_insert_iff,mem_singleton_iff] using p.property

private theorem close {x y : Pair} (h : dist x y < 1) : x = y := by
  have he : dist x.val y.val < 1 := h
  apply Subtype.ext
  rcases signs x with a | a <;> rcases signs y with b | b <;>
    norm_num [a,b,Real.dist_eq] at he <;> rw [a,b]

private theorem old_charts : ChartsNear old univ := by
  intro t x _
  refine ⟨univ ×ˢ ball x 1, isOpen_univ.prod isOpen_ball,
    ⟨mem_univ _,mem_ball_self (by norm_num)⟩, ?_⟩
  intro p hp q hq e
  have ht := congrArg Prod.fst e
  exact Prod.ext ht ((close hp.2).trans (close hq.2).symm)

private theorem gp (t : Time) : Compatible (old t) (fun c => coord t (c,0)) := by
  constructor
  · intro _ x y z hxy hxz hyz _ _ _
    have a := fun h => hxy (Subtype.ext h)
    have b := fun h => hxz (Subtype.ext h)
    have c := fun h => hyz (Subtype.ext h)
    rcases signs x with hx|hx <;> rcases signs y with hy|hy <;> rcases signs z with hz|hz <;>
      first | exact a (hx.trans hy.symm) | exact b (hx.trans hz.symm) | exact c (hy.trans hz.symm)
  · intro u v _ h
    exact (h (Subsingleton.elim u v)).elim
  · intro u v _ h
    exact (h (Subsingleton.elim u v)).elim

private theorem slice (t : Time) :
    ∃ r : ℝ, 0 < r ∧ InjOn (coord t) (ball ((),0) r) := by
  have eqn {x y : ℝ} (he : coord t ((),x) = coord t ((),y)) (h : x ≠ y) :
      x^2 + x*y + y^2 = t.val^2 := by
    have hzero : (x-y)*(x^2+x*y+y^2-t.val^2) = 0 := by
      rw [show (x-y)*(x^2+x*y+y^2-t.val^2) =
        coord t ((),x) - coord t ((),y) by unfold coord; dsimp; ring, he, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h))
  rcases t.property.1.eq_or_lt with h0|ht
  · refine ⟨1,one_pos,?_⟩
    rintro ⟨⟨⟩,x⟩ _ ⟨⟨⟩,y⟩ _ he
    refine Prod.ext rfl ?_
    change x = y
    by_contra h
    have hh := eqn he h
    rw [← h0] at hh
    nlinarith [sq_nonneg (x+y), sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
  · refine ⟨t.val/2,half_pos ht,?_⟩
    have small (x : ℝ) (hx : ((),x) ∈ ball ((),0) (t.val/2)) : x^2 < (t.val/2)^2 := by
      have h : dist x 0 < t.val/2 := (max_lt_iff.mp (mem_ball.mp hx)).2
      rw [Real.dist_eq,sub_zero] at h
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg x) (half_pos ht).le).mpr h
    rintro ⟨⟨⟩,x⟩ hx ⟨⟨⟩,y⟩ hy he
    refine Prod.ext rfl ?_
    change x = y
    by_contra h
    nlinarith only [small x hx, small y hy, eqn he h, sq_nonneg (x-y),sq_nonneg t.val]

private def sign (i : Fin 2) : Pair :=
  if i = 0 then ⟨-1,by rw [mem_sphere_zero_iff_norm]; norm_num⟩
  else ⟨1,by rw [mem_sphere_zero_iff_norm]; norm_num⟩

private theorem sign_inj : Injective sign := by
  intro i j he
  have h := congrArg Subtype.val he
  fin_cases i <;> fin_cases j <;> norm_num [sign] at h <;> rfl

private theorem crossing (t : Time) :
    FourAt (Sum.elim (old t) (coord t ∘ taper (fun _ => t.val))) 0 := by
  let tubes (i : Fin 2) := ((),sign i)
  have hi : Injective tubes := fun _ _ he => sign_inj (congrArg Prod.snd he)
  let p := Sum.map sign tubes
  have hp : Injective p := sign_inj.sumMap hi
  have eqn (i : Fin 2 ⊕ Fin 2) :
      Sum.elim (old t) (coord t ∘ taper (fun _ => t.val)) (p i) = 0 := by
    cases i with
    | inl i => rfl
    | inr i =>
      change (t.val * (sign i).val) * ((t.val * (sign i).val)^2 - t.val^2) = 0
      rcases signs (sign i) with h | h <;> rw [h] <;> ring
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  exact ⟨p ∘ e, hp.comp e.injective, fun i => eqn (e i)⟩

/-- All hypotheses except joint local injectivity hold, but arbitrarily
small positive *constant* widths can produce a new quadruple. -/
theorem fixed_time_charts_fail :
    Continuous (fun p : Time × Pair => old p.1 p.2) ∧
    Continuous (fun p : Time × Unit × ℝ => coord p.1 p.2) ∧ ChartsNear old univ ∧
    (∀ t, Compatible (old t) (fun c => coord t (c,0))) ∧
    (∀ t, ∃ r : ℝ, 0 < r ∧ InjOn (coord t) (ball ((),0) r)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t : Time, t.val ∈ Ioo 0 ε ∧ ¬ FourAt (old t) 0 ∧
      FourAt (Sum.elim (old t) (coord t ∘ taper (fun _ => t.val))) 0 := by
  refine ⟨continuous_const, ?_, old_charts, gp, slice, ?_⟩
  · exact continuous_snd.snd.mul ((continuous_snd.snd.pow 2).sub
      ((continuous_fst.subtype_val).pow 2))
  intro ε hε
  have hp := lt_min (half_pos hε) one_pos
  let t : Time := ⟨min (ε/2) 1, hp.le,min_le_right _ _⟩
  refine ⟨t,⟨hp,(min_le_left _ _).trans_lt (half_lt_self hε)⟩,?_,crossing t⟩
  rintro ⟨p,hp',_⟩
  have zero : coord t ((),0) = 0 := by simp [coord]
  exact (gp t).one () (p 0) (p 1) (p 2) (hp'.ne (by decide)) (hp'.ne (by decide))
    (hp'.ne (by decide)) zero.symm zero.symm zero.symm

/-- Applying the positive theorem to this compact model identifies exactly
the failed chart hypothesis. -/
theorem no_joint_chart : ¬ ChartsNear coord (sectionAt Unit 0) := by
  intro h
  obtain ⟨hf,hn,ho,hgp,_,bad⟩ := fixed_time_charts_fail
  obtain ⟨r,hr,good⟩ := uniform_tapers hf hn hgp ho h
  obtain ⟨t,ht,hno,yes⟩ := bad r hr
  exact hno (((good t (fun _ => t.val) (fun _ => ht)).2 0).mp yes)

end SliceTest
end Routing
end

#print axioms Routing.Compatible.all_old
#print axioms Routing.Compatible.four_iff
#print axioms Routing.Compatible.restrict
#print axioms Routing.Compatible.outside
#print axioms Routing.uniform_separation
#print axioms Routing.ChartsNear.of_derivative
#print axioms Routing.normal_derivative_injective
#print axioms Routing.immersed_differential
#print axioms Routing.normal_differential
#print axioms Routing.ChartsNear.uniform
#print axioms Routing.uniform_tubes
#print axioms Routing.uniform_tapers
#print axioms Routing.SliceTest.fixed_time_charts_fail
#print axioms Routing.SliceTest.no_joint_chart
