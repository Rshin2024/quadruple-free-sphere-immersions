import LayoutMovie

/-! # The preliminary change to common parameter intervals -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core Fit Ready Safe)
open MarkedProfile (mix)

variable {F : Movie} {u : U} {L : ℝ} {D : Data F u L} {W e j : Width}

def slide (a b : Width) (t : ℝ) : Width :=
  fun i => mix (Real.smoothTransition t) (a i) (b i)

theorem slide_smooth (a b : Width) (i : J) : ContDiff ℝ ∞ (fun t => slide a b t i) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

@[simp] theorem slide_zero (a b : Width) : slide a b 0 = a := by
  funext i; simp [slide,mix]

@[simp] theorem slide_one (a b : Width) : slide a b 1 = b := by
  funext i; simp [slide,mix]

theorem slide_smaller {a b : Width} (h : b ≤ a) (t : ℝ) : slide a b t ≤ a := by
  intro i
  unfold slide mix
  linarith only [mul_le_mul_of_nonneg_left (h i) (Real.smoothTransition.nonneg t)]

theorem Choice.interpolate (H : Ready D W) (h : Choice D e j W) (t : ℝ) :
    Choice D (slide D.stop e t) (slide D.join j t) W := by
  have h' := initial H
  have h0 := Real.smoothTransition.nonneg t
  have h1 := sub_nonneg.mpr (Real.smoothTransition.le_one t)
  refine ⟨?_,slide_smaller h.short t,?_⟩
  · intro i
    unfold slide mix
    linarith only [mul_le_mul_of_nonneg_left (h'.long i) h1,
      mul_le_mul_of_nonneg_left (h.long i) h0]
  intro i
  have ha := (h.fit i).2
  have hb := (H.fit i).2
  refine ⟨(h.fit i).1,ha.pos,ha.width,ha.thin,?_,?_,?_⟩
  · have h2 := MarkedProfile.mix_pos (Tubes.clock_mem t)
      (sub_pos.mpr hb.join) (sub_pos.mpr ha.join)
    unfold slide mix; unfold mix at h2
    linarith
  · unfold slide mix
    linarith only [mul_le_mul_of_nonneg_left hb.stem h1,mul_le_mul_of_nonneg_left ha.stem h0]
  · have h2 := MarkedProfile.mix_pos (Tubes.clock_mem t)
      (sub_pos.mpr hb.rim) (sub_pos.mpr ha.rim)
    unfold slide mix; unfold mix at h2
    linarith

def change (H : Ready D W) (h : Choice D e j W) (hj : j ≤ D.join) : Editing D W where
  stop := slide D.stop e
  join := slide D.join j
  moves := slide_smooth _ _
  cuts := slide_smooth _ _
  valid := h.interpolate H
  smaller := slide_smaller hj
  original := H

variable {f : Map} {K : Kit} {k : Width} {η : ℝ}

theorem read_change {D : Data (fun _ => f) u L}
    (h : Realizes (fun _ => K) K.stop K.rim k D)
    (H : Editing D (fun _ => η)) (t : ℝ) :
    H.run t = (K.recut (H.stop t)).apply f (H.join t) L η := by
  change Tubes.attach f (fun i => D.foot i 0)
    (fun i => D.tube i 0 ∘ lift (D.stop i) (H.stop t i))
    L (H.stop t) (H.join t) D.rim (fun _ => η) = _
  rw [h.foot,h.tube,h.stop,h.rim]
  rfl

theorem Realizes.joined_change {D : Data (fun _ => f) u L}
    (h : Realizes (fun _ => K) K.stop K.rim k D) (hf : Good u f)
    (H : Ready D (fun _ => η)) (hc : Choice D e j (fun _ => η)) (hj : j ≤ k) :
    Joined u (K.apply f k L η) ((K.recut e).apply f j L η) := by
  let E := change H hc (by rw [h.join];exact hj)
  refine ⟨E.run,E.allowed (Tubes.static_allowed hf),?_,?_⟩
  · rw [read_change h E]
    change (K.recut (slide D.stop e 0)).apply f (slide D.join j 0) L η = _
    rw [slide_zero,slide_zero,h.stop,Kit.recut_same,h.join]
  rw [read_change h E]
  change (K.recut (slide D.stop e 1)).apply f (slide D.join j 1) L η = _
  rw [slide_one,slide_one]

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Realizes.joined_change
