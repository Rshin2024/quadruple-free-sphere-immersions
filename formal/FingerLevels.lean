import FingerOctant
import ConvertCalibrationLevel

/-!
# Identifying the old three sheets in the moving chart

In a neighborhood of the spacetime origin the first three equations
alone cut out the old, stationary image. In particular the equation
of the passing finger is omitted from the chamber test.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (polar)
open SphereQ.Convert (site eventNormal)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}
  {b : Fin 3 → Bool} (M : EventModel F t (K.tube 0) K.four A ε)

theorem support_closed (K : Data u f) : IsClosed K.support :=
  ((isCompact_closedBall (0:P) K.rim).image K.smooth_foot.continuous).isClosed

def sheet_index (j : Fin 3) := (M.p.symm j).castSucc

theorem includes_point (j : Fin 3) : K.points j ∈ M.U (sheet_index M j) := by
  have hx := M.centre (M.p.symm j).castSucc
  rw [at_center,M.order.first,Equiv.apply_symm_apply,K.first_three] at hx
  exact hx

theorem old_fibres (hf : ∀ s z, z ∉ K.support → F s z = f z) :
    ∀ᶠ w : World in 𝓝 0,
      K.tube 0 + w.2 ∈ range f ↔ ∃ i : Fin 3, M.G w i.castSucc = 0 := by
  let V := ⋃ i : Fin 3, M.U (sheet_index M i) ∩ K.supportᶜ
  have ho : IsOpen V := isOpen_iUnion fun i =>
    (M.patches.open_sets _).inter (support_closed K).isOpen_compl
  have hclose : IsClosed (f '' Vᶜ) :=
    (ho.isClosed_compl.isCompact.image K.good.imm.1.continuous).isClosed
  have hout : K.tube 0 ∉ f '' Vᶜ := by
    rintro ⟨x,hx,he⟩
    obtain ⟨j,rfl⟩ := K.mark.full x he
    exact hx (mem_iUnion.mpr ⟨j,includes_point M j,K.retained j⟩)
  have hT : Tendsto (fun w : World => K.tube 0 + w.2) (𝓝 0) (𝓝 (K.tube 0)) := by
    simpa only [Prod.snd_zero,add_zero,Pi.add_def] using
      (continuous_const.add continuous_snd : Continuous
        (fun w : World => K.tube 0+w.2)).tendsto 0
  have hh (i : Fin 3) : ∀ᶠ w in 𝓝 (0:World),
      M.G w i.castSucc = 0 → K.tube 0 + w.2 ∈ range f := by
    let W := {z : Patch | param (K.four i.castSucc) z.2 ∉ K.support}
    have hW : W ∈ 𝓝 (0:Patch) := by
      have hc : Continuous (fun z : Patch => param (K.four i.castSucc) z.2) :=
        (param_smooth _).continuous.comp continuous_snd
      change (fun z : Patch => param (K.four i.castSucc) z.2) ⁻¹' K.supportᶜ ∈ 𝓝 0
      apply (hc.continuousAt (x:=0)).preimage_mem_nhds
      apply (support_closed K).isOpen_compl.mem_nhds
      simp only [Prod.snd_zero,at_center,K.first_three]
      exact K.retained i
    filter_upwards [(M.defining i.castSucc).cover W hW] with w hw
    intro h
    obtain ⟨z,hz,rfl⟩ := hw h
    let x := param (K.four i.castSucc) z.2
    refine ⟨x,?_⟩
    change f x = K.tube 0 + (F (t+z.1) x - K.tube 0)
    rw [hf _ _ hz];abel
  filter_upwards [M.local_fibres,hT.eventually_mem (hclose.isOpen_compl.mem_nhds hout),
    eventually_all.mpr hh] with w hw hmiss hhit
  constructor
  · rintro ⟨x,hx⟩
    have hv : x ∈ V := Classical.byContradiction fun hn => hmiss ⟨x,hn,hx⟩
    obtain ⟨i,hxi,hs⟩ := mem_iUnion.mp hv
    have h₁ := (hw.2 (sheet_index M i)).iff.mpr ⟨x,hxi,by
      change F (t+w.1) x - K.tube 0 = w.2
      rw [hf _ _ hs,hx,add_sub_cancel_left]⟩
    exact ⟨i,by simpa only [sheet_index,M.order.first,Equiv.apply_symm_apply] using h₁⟩
  rintro ⟨i,hi⟩
  exact hhit i hi

end SphereQ.Finger
end
#print axioms SphereQ.Finger.old_fibres
