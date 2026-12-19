import SleeveTransport

/-!
# Enforcing both prescribed end frames

Compare each endpoint with the transported frame in domain coordinates.
The two correction paths fix the first basis vector and end at the
identity at the foot. Evaluate them at two sliding stations and multiply.
This leaves the axial vector unchanged and matches all three given edges.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

abbrev Adjust := Section →L[ℝ] Section

theorem correction {F G : ℝ → Full} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hi : ∀ q ∈ I, Injective (F q)) (hj : ∀ q ∈ I, Injective (G q))
    (hcol : ∀ q ∈ I, G q (1,0) = F q (1,0)) (hend : G 1 = F 1) :
    ∃ K : ℝ → Adjust, ContDiff ℝ ∞ K ∧ K 1 = ContinuousLinearMap.id ℝ Section ∧
      ∀ q ∈ I, Injective (K q) ∧ K q (1,0) = (1,0) ∧ (F q).comp (K q) = G q := by
  obtain ⟨R,hR,hr⟩ := smooth_inverse hF hi
  refine ⟨fun q => (R q).comp (G q),hR.clm_comp hG,?_,?_⟩
  · dsimp only
    rw [hend]
    exact ContinuousLinearMap.ext (hr 1 one_mem).1
  intro q hq
  obtain ⟨hl,hh⟩ := hr q hq
  refine ⟨hh.injective.comp (hj q hq),?_,?_⟩
  · change R q (G q (1,0)) = _
    rw [hcol q hq,hl]
  · exact ContinuousLinearMap.ext (fun x => hh (G q x))

def slide (s q : ℝ) := (1-s)*q+s

theorem slide_mem {s q : ℝ} (hs : s ∈ I) (hq : q ∈ I) : slide s q ∈ I := by
  unfold slide
  constructor <;> nlinarith [hs.1,hs.2,hq.1,hq.2]

theorem flip_mem {s : ℝ} (hs : s ∈ I) : 1-s ∈ I :=
  ⟨by linarith [hs.2],by linarith [hs.1]⟩

structure FramePath (A : Axis) (H : Foot) (B₀ B₁ : Chart) (M : Square → Full) : Prop where
  smooth : ContDiff ℝ ∞ M
  rank : ∀ t ∈ I, ∀ q ∈ I, Injective (M (t,q))
  axial : ∀ t ∈ I, ∀ q ∈ I, M (t,q) (1,0) = velocity A t q
  foot : ∀ t ∈ I, M (t,1) = capFrame A H t
  left : ∀ q ∈ I, M (0,q) = fderiv ℝ B₀ (q,0)
  right : ∀ q ∈ I, M (1,q) = fderiv ℝ B₁ (q,0)

theorem Input.extend_frames (h : Input A H B₀ B₁ room d b c) :
    ∃ M, FramePath A H B₀ B₁ M := by
  have hi (t : ℝ) (ht : t ∈ I) : Injective (capFrame A H t) := h.transverse t ht
  have ha (t : ℝ) (_ : t ∈ I) : capFrame A H t (1,0) = velocity A t 1 := by
    simp [capFrame,columns_apply]
  obtain ⟨M,hM,hM1,hMi⟩ := transport (velocity_smooth h.axes) h.speed
    (cap_smooth h.axes h.feet) hi ha
  have adjust (s : ℝ) (hs : s ∈ I) (B : Chart) (he : End A H room d b c s B) :
      ∃ K : ℝ → Adjust, ContDiff ℝ ∞ K ∧ K 1 = ContinuousLinearMap.id ℝ Section ∧
        ∀ q ∈ I, Injective (K q) ∧ K q (1,0) = (1,0) ∧
        (M (s,q)).comp (K q) = fderiv ℝ B (q,0) := by
    apply correction (F:=fun q => M (s,q)) (G:=fun q => fderiv ℝ B (q,0))
    · exact hM.comp (contDiff_const.prodMk contDiff_id)
    · exact (he.smooth.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)
    · exact fun q hq => (hMi s hs q hq).1
    · exact he.rank
    · exact fun q hq => (axis_column he.smooth h.axes he.axis hq).trans (hMi s hs q hq).2.symm
    · exact (end_frame h.axes h.foot_pos he).trans (hM1 s).symm
  obtain ⟨K,hK,hK1,hKi⟩ := adjust 0 zero_mem B₀ h.left
  obtain ⟨J,hJ,hJ1,hJi⟩ := adjust 1 one_mem B₁ h.right
  let R := fun z : Square => (M z).comp ((K (slide z.1 z.2)).comp (J (slide (1-z.1) z.2)))
  have h₀ : ContDiff ℝ ∞ (fun z : Square => slide z.1 z.2) := by unfold slide;fun_prop
  have h₁ : ContDiff ℝ ∞ (fun z : Square => slide (1-z.1) z.2) := by unfold slide;fun_prop
  refine ⟨R,hM.clm_comp ((hK.comp h₀).clm_comp (hJ.comp h₁)),?_,?_,?_,?_,?_⟩
  · intro t ht q hq
    exact (hMi t ht q hq).1.comp
      ((hKi _ (slide_mem ht hq)).1.comp (hJi _ (slide_mem (flip_mem ht) hq)).1)
  · intro t ht q hq
    simp only [R,ContinuousLinearMap.comp_apply,(hJi _ (slide_mem (flip_mem ht) hq)).2.1,
      (hKi _ (slide_mem ht hq)).2.1]
    exact (hMi t ht q hq).2
  · intro t _
    have h2 (r : ℝ) : slide r 1 = 1 := by unfold slide;ring
    simp [R,h2,hK1,hJ1,hM1]
  · intro q hq
    simpa [R,slide,hJ1] using (hKi q hq).2.2
  · intro q hq
    simpa [R,slide,hK1] using (hJi q hq).2.2

def lateral (M : Square → Full) (t q : ℝ) : Frame :=
  (M (t,q)).comp (ContinuousLinearMap.inr ℝ ℝ P)

theorem FramePath.lateral_smooth {M : Square → Full} (h : FramePath A H B₀ B₁ M) :
    ContDiff ℝ ∞ (uncurry (lateral M)) :=
  h.smooth.clm_comp contDiff_const

theorem FramePath.split {M : Square → Full} (h : FramePath A H B₀ B₁ M)
    (ht : t ∈ I) (hq : q ∈ I) : columns (velocity A t q) (lateral M t q) = M (t,q) := by
  apply ContinuousLinearMap.ext
  rintro ⟨r,p⟩
  rw [columns_apply,← h.axial t ht q hq]
  change r • M (t,q) (1,0) + M (t,q) (0,p) = _
  rw [← map_smul,← map_add]
  simp

end SphereQ.Sleeves
end
