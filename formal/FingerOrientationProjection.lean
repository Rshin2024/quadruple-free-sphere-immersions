import FingerOrientationData

/-!
# Transverse projection of the moving cap

The slide preserves transverse coordinates inside the straight part
of the tube. Further along the shaft it fixes the entire disk. This
holds for each material point at all times, so it survives a tilt
which changes time by a different amount for each point. Differentiating
this equality of projections suffices to compare the determinants.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Finger
open Attachments (Side pressure polar)
open SphereQ.Convert (eventBits calibration eventNormal)
open Tubes (Section)
open Mount (e₁ e₂)
open TestSpheres (det orientation)

variable {u : U} {f : SphereQ.Map} {K : Data u f} {τ : GP.Tilt}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ}

theorem Data.axisVector_eq {T : Section ≃L[ℝ] Y}
    (he : ∀ z : Section, z.1^2 + ‖z.2‖^2 < K.reserve^2 → K.tube z = K.tube 0 + T z) :
    K.axisVector = T (1,0) := by
  have hc : Continuous (fun z : Section => z.1^2 + ‖z.2‖^2) := by fun_prop
  have h0 : (0:Section).1^2 + ‖(0:Section).2‖^2 < K.reserve^2 := by
    simpa using sq_pos_of_pos K.toShape.reserve_pos
  have hh : K.tube =ᶠ[𝓝 0] fun z => K.tube 0 + T z := by
    filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with z hz
    exact he z hz
  rw [Data.axisVector,hh.fderiv_eq,(T.hasFDerivAt.const_add _).fderiv]
  rfl

theorem det_axial (v a b : Y) (r s : ℝ) :
    det v (r • v + a) (s • v + b) = det v a b := by
  simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem pressure_transverse {a : P → S} {g : SphereQ.Map} {v : Y} {E : Y →L[ℝ] P}
    (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (hf : Imm f) (hg : Imm g)
    (hk : ∀ y, E y = 0 → ∃ r : ℝ, y = r • v)
    (he : E ∘ (f ∘ a) =ᶠ[𝓝 0] E ∘ (g ∘ a)) :
    pressure f a 0 v = pressure g a 0 v := by
  have hf' := (hf.1.comp ha).contDiff.differentiable (by simp) (0:P)
  have hg' := (hg.1.comp ha).contDiff.differentiable (by simp) (0:P)
  have hd := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ E.differentiableAt hf',fderiv_comp _ E.differentiableAt hg',
    E.fderiv,E.fderiv] at hd
  have hs (p : P) : ∃ r : ℝ, fderiv ℝ (f ∘ a) 0 p =
      r • v + fderiv ℝ (g ∘ a) 0 p := by
    obtain ⟨r,hr⟩ := hk (fderiv ℝ (f ∘ a) 0 p - fderiv ℝ (g ∘ a) 0 p) (by
      rw [map_sub,sub_eq_zero]
      exact DFunLike.congr_fun hd p)
    exact ⟨r,sub_eq_iff_eq_add.mp hr⟩
  obtain ⟨r,hr⟩ := hs e₁
  obtain ⟨s,hs'⟩ := hs e₂
  simp only [pressure,hr,hs',det_axial]

theorem Data.project_move {T : Section ≃L[ℝ] Y} {E : Y →L[ℝ] P}
    (he : ∀ z : Section, z.1^2 + ‖z.2‖^2 < K.reserve^2 → K.tube z = K.tube 0 + T z)
    (hE : ∀ z, E (T z) = z.2) (s : ℝ) {p : P} (hp : ‖p‖ < K.rim) :
    E (K.move s (K.foot p)) = E (K.bubble (K.foot p)) := by
  rw [Data.move,Data.play,Data.bubble,K.on_foot _ _ hp,K.on_foot _ _ hp]
  change E (K.tube (K.toShape.slide (K.toShape.phase s) (K.initial p))) = _
  rcases le_total (K.initial p).1 (8*K.toShape.h) with hh|hh
  · have hs := K.toShape.constant_shell.image 0 p hp.le
    rw [he _ (hs.slide_early hh (K.toShape.phase_range s)),he _ (hs.early hh),
      map_add,map_add,hE,hE]
    rfl
  rw [Shape.slide,K.toShape.push_late _ hh,Prod.eta]

theorem Data.tilt_pressure (h : Round K) (safe : GP.Safe K.move τ) (s : ℝ) :
    pressure (GP.tilted K.move τ s) K.foot 0 K.axisVector =
    pressure K.bubble K.foot 0 K.axisVector := by
  obtain ⟨T,_,he⟩ := h
  let E := (ContinuousLinearMap.snd ℝ ℝ P).comp T.symm.toContinuousLinearMap
  have hE (z : Section) : E (T z) = z.2 := congrArg Prod.snd (T.symm_apply_apply z)
  apply pressure_transverse (E:=E) K.smooth_foot ((safe.regular K.move_regular).2 s)
    K.bubble_good.imm
  · intro y hy
    refine ⟨(T.symm y).1,?_⟩
    rw [Data.axisVector_eq he,← map_smul]
    apply T.symm.injective
    rw [T.symm_apply_apply]
    exact Prod.ext (by simp) (by simpa using (show (T.symm y).2 = 0 from hy))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds K.zero_mem)] with p hp
  exact Data.project_move he hE (GP.oldTime K.move τ (K.foot p) s) hp

theorem Data.polar_ne (K : Data u f) : polar K.foot 0 ≠ 0 :=
  Attachments.polar_ne K.smooth_foot (Attachments.transfer_rank K.smooth_foot K.good.imm
    outward_regular (K.base_rank K.zero_mem))

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.tilt_pressure
