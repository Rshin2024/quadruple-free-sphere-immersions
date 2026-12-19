import ReadWall

/-!
# The two sides reached by an ascending path

An increasing defining function along the path fixes the direction of
crossing. The access paths run in the chart on opposite sides of the
wall, meeting precisely the two centre choices of the wall switch.
-/

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold
namespace SphereQ.Insertion
open Attachments (Side)
open Attachments.Pass (system)
open WallSwitch (Wall Ambient patch branch normal origin)
open TestSpheres (orientation det)

variable {u : U} {f : Map} {C : Ambient} {y : S} {L : ℝ}
  {β : Bool} {R : Y} {t : ℝ} {γ : ℝ → Y}

def signedPosition (C : Ambient) (y : S) (β : Bool) (Z : Y) : ℝ :=
  hand y β * (C.toLocal Z).1

theorem signedPosition_zero (h : Wall f y u C L) (β : Bool) :
    signedPosition C y β (f y) = 0 := by
  rw [signedPosition,← h.center,C.left,Prod.fst_zero,mul_zero]

theorem slope_sign (h : Wall f y u C L) (hf : Imm f) (hs : Side f (patch y) 0 (-R) β)
    {φ : Y → ℝ} (hd : DifferentiableAt ℝ φ (f y))
    (hz : ∀ᶠ p in 𝓝 0, φ (f (patch y p)) = 0)
    (hr : 0 < fderiv ℝ φ (f y) R) (hc : ContDiff ℝ ∞ γ) (ht : γ t = f y)
    (hv : ∃ m > (0 : ℝ), HasDerivAt (φ ∘ γ) m t) :
    0 < deriv (signedPosition C y β ∘ γ) t := by
  obtain ⟨m,hm,hv⟩ := hv
  have hγ := (hc.differentiable (by simp) t).hasDerivAt
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq t hγ ht.symm
  have hv' : 0 < fderiv ℝ φ (f y) (deriv γ t) := (he.unique hv).symm ▸ hm
  have h₁ := (C.inverse_smooth.differentiable (by simp) (f y)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq t hγ ht.symm
  have h₂ := (hasFDerivAt_fst (𝕜 := ℝ) (p := C.toLocal (γ t))).comp_hasDerivAt t h₁
  have heq : deriv (signedPosition C y β ∘ γ) t = hand y β * comp1 C f y (deriv γ t) :=
    (h₂.const_mul (hand y β)).deriv
  rw [heq]
  exact rise_side h hf hs hd hz hr hv'

theorem pass_center (h : Wall f y u C L) (s : Fin 3 → Bool) (β : Bool) :
    (system C y L s β).center = C.toWorld (origin (hand y β * L)) := by
  have hsize : |hand y β * L| ≤ L := by
    rw [(hand_sign y β).abs,abs_of_pos h.positive]
  rw [Attachments.Pass.center h,(h.segment hsize).1,Attachments.Pass.positiveNormal,
    smul_smul,hand,mul_right_comm]

theorem nearby_system (h : Wall f y u C L) (s : Fin 3 → Bool)
    {Z : Y} (hsize : ‖C.toLocal Z‖ ≤ 10*L) (hz : 0 < signedPosition C y β Z) :
    JoinedIn (u \ range f) Z (system C y L s β).center := by
  obtain ⟨h₁,h₂⟩ := Access.signed_axis (L := L) (hand_sign y β)
    (r := L) ⟨h.positive,by linarith [h.positive]⟩
  have hj := Access.same_side h hsize h₁ hz h₂
  rwa [C.right,← pass_center h s β] at hj


theorem crossing_sides (h : Wall f y u C L) {a : Y} (hc : ContDiff ℝ ∞ γ)
    (ht : γ t = f y) (ht' : 0 < t) (hv : 0 < deriv (signedPosition C y β ∘ γ) t)
    (hb : ∀ w ∈ Ico (0 : ℝ) t, γ w ∈ u \ range f)
    (ha : ∀ᶠ w in 𝓝[>] t, JoinedIn (range f)ᶜ a (γ w)) (s : Fin 3 → Bool) :
    JoinedIn (u \ range f) (γ 0) (system C y L s (!β)).center ∧
      JoinedIn (range f)ᶜ a (system C y L s β).center := by
  let g := signedPosition C y β ∘ γ
  have hg : DifferentiableAt ℝ g t := by
    by_contra hn
    exact hv.ne' (deriv_zero_of_not_differentiableAt hn)
  have hzero : g t = 0 := by rw [show g t = signedPosition C y β (γ t) from rfl,ht,
    signedPosition_zero h]
  have hsmall : ∀ᶠ w in 𝓝 t, ‖C.toLocal (γ w)‖ < 10*L := by
    have h0 : ‖C.toLocal (γ t)‖ < 10*L := by
      rw [ht,← h.center,C.left,norm_zero]
      linarith [h.positive]
    exact (((C.inverse_smooth.continuous.comp hc.continuous).norm).tendsto t).eventually
      (gt_mem_nhds h0)
  have hsign : ∀ᶠ w in 𝓝[≠] t, 0 < slope g t w :=
    hg.hasDerivAt.tendsto_slope.eventually (lt_mem_nhds hv)
  constructor
  · obtain ⟨w,hwt,hw₀,hsz,hsl⟩ :=
      ((show ∀ᶠ w in 𝓝[<] t, w < t from self_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht')).and
          ((eventually_nhdsWithin_of_eventually_nhds hsmall).and
            (hsign.filter_mono (nhdsLT_le_nhdsNE t))))).exists
    rw [slope_def_field,hzero,sub_zero,div_pos_iff] at hsl
    have hneg : g w < 0 := (hsl.resolve_left (fun h => (sub_neg.mpr hwt).not_ge h.2.le)).1
    have hp : 0 < signedPosition C y (!β) (γ w) := by
      rw [signedPosition,hand_not,neg_mul]
      exact neg_pos.mpr hneg
    refine JoinedIn.trans ?_ (nearby_system h s hsz.le hp)
    have hline : Continuous (fun r : ℝ => γ (r*w)) :=
      hc.continuous.comp (continuous_id.mul continuous_const)
    refine JoinedIn.ofLine hline.continuousOn (by simp) (by simp) ?_
    rintro _ ⟨r,hr,rfl⟩
    exact hb _ ⟨mul_nonneg hr.1 hw₀.le,
      (mul_le_of_le_one_left hw₀.le hr.2).trans_lt hwt⟩
  · obtain ⟨w,hwt,hj,hsz,hsl⟩ :=
      ((show ∀ᶠ w in 𝓝[>] t, t < w from self_mem_nhdsWithin).and
        (ha.and ((eventually_nhdsWithin_of_eventually_nhds hsmall).and
          (hsign.filter_mono (nhdsGT_le_nhdsNE t))))).exists
    rw [slope_def_field,hzero,sub_zero,div_pos_iff] at hsl
    have hp : 0 < g w := (hsl.resolve_right (fun h => (sub_pos.mpr hwt).not_ge h.2.le)).1
    exact hj.trans ((nearby_system h s hsz.le (β := β) hp).mono fun _ hx => hx.2)

end SphereQ.Insertion
end
#print axioms SphereQ.Insertion.crossing_sides
