import EversionLowerOrientation

/-!
# Increasing local parameters with compact windows

Each regular zero of the residual has an inverse chart whose real
coordinate increases in the chosen orientation. A closed subinterval
provides a compact piece of the zero set with two controlled ends.
-/

noncomputable section
open Set Filter Metric Function Module
open ChartMovie.Crossing (derivative_equiv)
open scoped ContDiff Topology
namespace SphereQ.Boundary

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Arc (e : (Z × ℝ) ≃L[ℝ] E) (f : E → Z) where
  p : ℝ → E
  l : E →L[ℝ] ℝ
  a : ℝ
  b : ℝ
  lt : a < b
  clock : ∀ t ∈ Icc a b, l (p t) = t
  pos : ∀ t ∈ Icc a b, 0 < weight e f l (p t)
  motion : ∀ t ∈ Icc a b, Curve e f p t
  onto : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝 (p t), f x = 0 → p (l x) = x

variable {e : (Z × ℝ) ≃L[ℝ] E} {f : E → Z}

namespace Arc
variable (B : Arc e f) {t : ℝ} {x : E}

def closed := B.p '' Icc B.a B.b
def middle := B.p '' Ioo B.a B.b

theorem compact : IsCompact B.closed :=
  isCompact_Icc.image_of_continuousOn fun t ht => (B.motion t ht).continuousAt.continuousWithinAt

theorem interval {s : Set ℝ} (hs : s ⊆ Icc B.a B.b) (ht : t ∈ Icc B.a B.b) :
    B.p t ∈ B.p '' s ↔ t ∈ s := by
  constructor
  · rintro ⟨r,hr,he⟩
    have he' : r = t := (B.clock r (hs hr)).symm.trans
      ((congrArg B.l he).trans (B.clock t ht))
    exact he' ▸ hr
  · exact fun h => ⟨t,h,rfl⟩

theorem open_at (hx : x ∈ B.middle) :
    ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ B.middle := by
  obtain ⟨t,ht,rfl⟩ := hx
  have ht' := Ioo_subset_Icc_self ht
  have hm : B.l (B.p t) ∈ Ioo B.a B.b := by rwa [B.clock t ht']
  filter_upwards [B.l.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hm),
    B.onto t ht'] with y hy he
  exact fun h => ⟨_,hy,he h⟩

theorem remove {K : Set E} (hc : IsCompact K) (hz : ∀ x ∈ K, f x = 0) :
    IsCompact (K \ B.middle) := by
  apply hc.of_isClosed_subset _ sdiff_subset
  apply isClosed_iff_frequently.mpr
  intro x hx
  have hm := isClosed_iff_frequently.mp hc.isClosed x (hx.mono fun _ h => h.1)
  refine ⟨hm,?_⟩
  intro he
  obtain ⟨y,hy,hh⟩ := (hx.and_eventually (B.open_at he)).exists
  exact hy.2 (hh (hz y hy.1))

end Arc

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

theorem arc_through (e : (Z × ℝ) ≃L[ℝ] E) {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hx : f x = 0) (hs : Surjective (fderiv ℝ f x)) :
    ∃ B : Arc e f, x ∈ B.middle := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨l,hl⟩ := positive_row e hs
  let g := fun y => (f y,l y)
  have hd (y : E) (h : ContDiffAt ℝ ∞ f y) :
      HasFDerivAt g ((fderiv ℝ f y).prod l) y :=
    (h.differentiableAt (by simp)).hasFDerivAt.prodMk l.hasFDerivAt
  have hfx := hf.self_of_nhds
  have hg : ContDiffAt ℝ ∞ g x := hfx.prodMk l.contDiff.contDiffAt
  have hi : Injective (fderiv ℝ g x) := by
    rw [(hd x hfx).fderiv]
    exact (gauge_ne e).mp hl.ne'
  obtain ⟨A,hA⟩ := derivative_equiv hg hi (equal_dim e)
  let P := hg.toOpenPartialHomeomorph _ hA (by simp)
  have hxP : x ∈ P.source := hg.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hpx : P x = (0,l x) := Prod.ext hx rfl
  have htarget : (0,l x) ∈ P.target := hpx ▸ P.map_source hxP
  let p := fun t => P.symm (0,t)
  have hp : p (l x) = x := by change P.symm (0,l x) = x; rw [← hpx,P.left_inv hxP]
  have ht : Tendsto p (𝓝 (l x)) (𝓝 x) := by
    have hc : ContinuousAt p (l x) := (P.continuousAt_symm htarget).comp
      (f := fun s => (0,s)) (continuousAt_const.prodMk continuousAt_id)
    simpa only [hp] using hc.tendsto
  have hpos : ∀ᶠ y in 𝓝 x, 0 < weight e f l y := by
    have h0 : 0 < weight e f l x := by
      rw [weight,l.fderiv]
      exact hl
    exact (weight_continuousAt e hfx l.contDiff.contDiffAt).tendsto.eventually (lt_mem_nhds h0)
  have hw : ∀ᶠ t in 𝓝 (l x), ((0 : Z),t) ∈ P.target :=
    ((continuous_const.prodMk continuous_id).tendsto (l x)).eventually
      (P.open_target.eventually_mem htarget)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hw.and (ht.eventually (hf.and hpos)))
  have hlt : l x - r < l x ∧ l x < l x + r := ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  have hdata (t : ℝ) (ht' : t ∈ Icc (l x-r) (l x+r)) :
      ((0 : Z),t) ∈ P.target ∧ ContDiffAt ℝ ∞ f (p t) ∧ 0 < weight e f l (p t) := by
    apply hsub
    rwa [Real.closedBall_eq_Icc]
  have hclock (t : ℝ) (ht' : t ∈ Icc (l x-r) (l x+r)) :
      l (p t) = t := congrArg Prod.snd (P.right_inv (hdata t ht').1)


  have hm (t : ℝ) (ht' : t ∈ Icc (l x-r) (l x+r)) : Curve e f p t := by
    obtain ⟨ht₁,ht₂,ht₃⟩ := hdata t ht'
    have hv : 0 < gauge e (fderiv ℝ f (p t)) l := by
      rwa [weight,l.fderiv] at ht₃
    have hpg : ContDiffAt ℝ ∞ g (p t) := ht₂.prodMk l.contDiff.contDiffAt
    have hij : Injective (fderiv ℝ g (p t)) := by
      rw [(hd _ ht₂).fderiv]
      exact (gauge_ne e).mp hv.ne'
    obtain ⟨B,hB⟩ := derivative_equiv hpg hij (equal_dim e)
    let v := B.symm (0,1)
    have hv' : (fderiv ℝ f (p t) v,l v) = (0,1) := by
      have he := (hd _ ht₂).unique hB
      exact (DFunLike.congr_fun he v).trans (B.apply_symm_apply _)
    constructor
    · have hj : ∀ᶠ s in 𝓝 t, ((0 : Z),s) ∈ P.target :=
        ((continuous_const.prodMk continuous_id).tendsto t).eventually
          (P.open_target.eventually_mem ht₁)
      filter_upwards [hj] with s hs'
      exact congrArg Prod.fst (P.right_inv hs')
    · refine ⟨v,_,hv,?_,gauge_replace e (Prod.mk.inj hv').1 (Prod.mk.inj hv').2⟩
      have hI := P.hasFDerivAt_symm (f' := B) ht₁ hB
      exact hI.comp_hasDerivAt t ((hasDerivAt_const t (0 : Z)).prodMk (hasDerivAt_id' t))
  have hon (t : ℝ) (ht' : t ∈ Icc (l x-r) (l x+r)) :
      ∀ᶠ y in 𝓝 (p t), f y = 0 → p (l y) = y := by
    filter_upwards [P.eventually_left_inverse (P.map_target (hdata t ht').1)] with y hy
    intro he
    change P.symm (f y,l y) = y at hy
    rw [he] at hy
    exact hy
  let B : Arc e f := ⟨p,l,l x-r,l x+r,hlt.1.trans hlt.2,hclock,
    fun t ht' => (hdata t ht').2.2,hm,hon⟩
  exact ⟨B,l x,hlt,hp⟩

end SphereQ.Boundary
end
#print axioms SphereQ.Boundary.arc_through
