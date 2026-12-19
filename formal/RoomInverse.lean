import RoomLinear
import TubeRouting

/-!
# Joint smoothness of the time-dependent inverse

A smooth family of bijections with injective spatial derivatives gives a
smooth family of ambient diffeomorphisms. The inverse function theorem
is applied to the full space-time map, so dependence of the inverse on
time is included.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SphereQ.Rooms
open WallSwitch (Ambient)
open ChartMovie.Crossing (derivative_equiv)

structure Family (F : Spatial) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry F)
  bijective : ∀ t, Bijective (F t)
  rank : ∀ t x, Injective (fderiv ℝ (F t) x)

variable {F G : Spatial}

theorem Family.slice (h : Family F) (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  h.smooth.comp (f:=Prod.mk t) (contDiff_const.prodMk contDiff_id)

theorem Family.comp (hF : Family F) (hG : Family G) :
    Family (fun t => F t ∘ G t) where
  smooth := hF.smooth.comp (contDiff_fst.prodMk hG.smooth)
  bijective t := (hF.bijective t).comp (hG.bijective t)
  rank t x := WallSwitch.rank_comp (hG.slice t).contDiffAt (hF.slice t).contDiffAt
    (hG.rank t x) (hF.rank t _)

theorem Family.retime (h : Family F) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    Family (fun t => F (s t)) where
  smooth := h.smooth.comp ((hs.comp contDiff_fst).prodMk contDiff_snd)
  bijective t := h.bijective (s t)
  rank t := h.rank (s t)

theorem smooth_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f g : E → E}
    (hf : ContDiff ℝ ∞ f) (hi : ∀ x, Injective (fderiv ℝ f x))
    (hl : LeftInverse g f) (hr : RightInverse g f) : ContDiff ℝ ∞ g := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := hr.surjective y
  obtain ⟨M,hM⟩ := derivative_equiv hf.contDiffAt (hi x) rfl
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let T := hf.contDiffAt.toOpenPartialHomeomorph f hM hn
  have h0 : x ∈ T.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hM hn
  have h1 : f x ∈ T.target := T.map_source h0
  have he : g =ᶠ[𝓝 (f x)] T.symm := by
    filter_upwards [T.open_target.mem_nhds h1] with z hz
    exact hl.injective ((hr z).trans (T.right_inv hz).symm)
  apply (hf.contDiffAt.to_localInverse hM hn).congr_of_eventuallyEq
  exact he

def extendTime (F : Spatial) (z : ℝ × Y) : ℝ × Y := (z.1,F z.1 z.2)

theorem Family.joint_inverse (h : Family F)
    (hl : ∀ t, LeftInverse (G t) (F t)) (hr : ∀ t, RightInverse (G t) (F t)) :
    ContDiff ℝ ∞ (uncurry G) := by
  have hs : ContDiff ℝ ∞ (extendTime F) := contDiff_fst.prodMk h.smooth
  have hi (z : ℝ × Y) : Injective (fderiv ℝ (extendTime F) z) := by
    obtain ⟨B,hB,hi⟩ := Tubes.joint_rank h.smooth (h.rank z.1 z.2)
    change Injective (fderiv ℝ (fun p : ℝ × Y => (p.1,F p.1 p.2)) (z.1,z.2))
    rw [hB.hasFDerivAt.fderiv]
    exact hi
  have h₁ : LeftInverse (extendTime G) (extendTime F) :=
    fun z => Prod.ext rfl (hl z.1 z.2)
  have h₂ : RightInverse (extendTime G) (extendTime F) :=
    fun z => Prod.ext rfl (hr z.1 z.2)
  exact (smooth_inverse hs hi h₁ h₂).snd

theorem Family.realize (h : Family F) :
    ∃ Q : ℝ → Ambient, (∀ t, (Q t).toWorld = F t) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toWorld z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toLocal z.2) := by
  let G : Spatial := fun t => invFun (F t)
  have hl (t : ℝ) : LeftInverse (G t) (F t) := leftInverse_invFun (h.bijective t).1
  have hr (t : ℝ) : RightInverse (G t) (F t) := rightInverse_invFun (h.bijective t).2
  have hs := h.joint_inverse hl hr
  let Q := fun t => (⟨F t,G t,h.slice t,hs.comp (f:=Prod.mk t)
    (contDiff_const.prodMk contDiff_id),hl t,hr t⟩ : Ambient)
  exact ⟨Q,fun _ => rfl,h.smooth,hs⟩

theorem linear_family {M : ℝ → Lin} (hs : ContDiff ℝ ∞ M)
    (hi : ∀ t, Injective (M t)) : Family (fun t => ⇑(M t)) where
  smooth := (hs.comp contDiff_fst).clm_apply contDiff_snd
  bijective t := ⟨hi t,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f:=(M t).toLinearMap)).mp (hi t)⟩
  rank t x := by rw [(M t).fderiv];exact hi t

theorem translate_family {c : ℝ → Y} (hc : ContDiff ℝ ∞ c) :
    Family (fun t v => c t + v) where
  smooth := (hc.comp contDiff_fst).add contDiff_snd
  bijective t := ⟨fun _ _ => add_left_cancel,fun x => ⟨x-c t,add_sub_cancel _ _⟩⟩
  rank t x := by
    change Injective (fderiv ℝ (fun v => c t + id v) x)
    rw [((hasFDerivAt_id (𝕜:=ℝ) x).const_add (c t)).fderiv]
    exact injective_id

end SphereQ.Rooms
end
