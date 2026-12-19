import TubeMovie

/-!
# Synthesis and transport, with variable sizes and four independent widths

The threshold is chosen before any of the size or width functions.
It applies to every smooth choice with 0 < a(t) ≤ L and widths bounded
by a(t)/10⁶. Both ends are the proof-independent attach function.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {F : Movie} {u : U} {L r t a a' : ℝ} {W W' : Width}
  {D : Data F u L} {l : ℝ → ℝ} {w : ℝ → Width}

structure Small (L r a : ℝ) (W : Width) : Prop where
  size : a ∈ Ioc 0 L
  widths : ∀ i, W i ∈ Ioo 0 r
  thin : ∀ i, W i ≤ a/1000000

theorem threshold (D : Data F u L) (hf : Regular F) (hu : IsOpen u) :
    ∃ r > (0:ℝ), ∀ a W, Small L r a W → Safe D a W := by
  obtain ⟨r,hr,h⟩ := uniform D hf hu
  exact ⟨r,hr,fun _ W hW => ⟨h W hW.widths,hW.size,hW.thin⟩⟩

theorem small_exists (hr : 0 < r) (ha : a ∈ Ioc 0 L) :
    ∃ W, Small L r a W := by
  let η := min (r/2) (a/2000000)
  have hp : 0 < η := lt_min (half_pos hr) (by linarith [ha.1])
  exact ⟨fun _ => η,ha,fun _ => ⟨hp,(min_le_left _ _).trans_lt (by linarith)⟩,
    fun _ => (min_le_right _ _).trans (by linarith [ha.1])⟩

/-- The geometric data at the two ends are evaluated in their original
parameters, even when the working path is paused by a smooth clock. -/
def Data.motion (D : Data F u L) (l : ℝ → ℝ) (w : ℝ → Width) : Movie := fun t =>
  let s := Real.smoothTransition t
  D.walk s (l s) (w s)

theorem Data.beginning (D : Data F u L) (l : ℝ → ℝ) (w : ℝ → Width) (ht : t ≤ 0) :
    D.motion l w t = attach (F 0) (D.feet 0) (D.solids 0) (l 0) D.stop D.join D.rim (w 0) := by
  simp only [Data.motion,Real.smoothTransition.zero_of_nonpos ht]
  rfl

theorem Data.ending (D : Data F u L) (l : ℝ → ℝ) (w : ℝ → Width) (ht : 1 ≤ t) :
    D.motion l w t = attach (F 1) (D.feet 1) (D.solids 1) (l 1) D.stop D.join D.rim (w 1) := by
  simp only [Data.motion,Real.smoothTransition.one_of_one_le ht]
  rfl

def Data.schedule (D : Data F u L)
    (hl : ContDiff ℝ ∞ l) (hw : ∀ i, ContDiff ℝ ∞ (fun t => w t i))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Safe D (l t) (w t)) : Schedule D where
  time := Real.smoothTransition
  size t := l (Real.smoothTransition t)
  gauge t := w (Real.smoothTransition t)
  time_smooth := Real.smoothTransition.contDiff
  size_smooth := hl.comp Real.smoothTransition.contDiff
  width_smooth i := (hw i).comp Real.smoothTransition.contDiff
  time_mem := clock_mem
  valid t := hs _ (clock_mem t)

theorem Data.regular (D : Data F u L) (hf : Regular F)
    (hl : ContDiff ℝ ∞ l) (hw : ∀ i, ContDiff ℝ ∞ (fun t => w t i))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Safe D (l t) (w t)) :
    Regular (D.motion l w) := (D.schedule hl hw hs).regular hf

theorem Data.allowed (D : Data F u L) (hf : Allowed u F)
    (hl : ContDiff ℝ ∞ l) (hw : ∀ i, ContDiff ℝ ∞ (fun t => w t i))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Safe D (l t) (w t)) :
    Allowed u (D.motion l w) := (D.schedule hl hw hs).allowed hf

theorem Data.joined (D : Data F u L) (hf : Allowed u F)
    (hl : ContDiff ℝ ∞ l) (hw : ∀ i, ContDiff ℝ ∞ (fun t => w t i))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Safe D (l t) (w t)) :
    Joined u (D.walk 0 (l 0) (w 0)) (D.walk 1 (l 1) (w 1)) :=
  ⟨D.motion l w,D.allowed hf hl hw hs,D.beginning _ _ le_rfl,D.ending _ _ le_rfl⟩

theorem Small.mix (h : Small L r a W) (h' : Small L r a' W') (ht : t ∈ Icc (0:ℝ) 1) :
    Small L r (MarkedProfile.mix t a a')
      (fun i => MarkedProfile.mix t (W i) (W' i)) := by
  have ht' := sub_nonneg.mpr ht.2
  refine ⟨⟨mix_pos ht h.size.1 h'.size.1,?_⟩,fun i => mix_mem ht (h.widths i) (h'.widths i),
    fun i => ?_⟩
  · unfold MarkedProfile.mix
    linarith only [mul_le_mul_of_nonneg_left h.size.2 ht',mul_le_mul_of_nonneg_left h'.size.2 ht.1]
  · unfold MarkedProfile.mix
    linarith only [mul_le_mul_of_nonneg_left (h.thin i) ht',mul_le_mul_of_nonneg_left (h'.thin i) ht.1]

theorem interpolate (D : Data F u L) (hf : Allowed u F)
    (h : ∀ a W, Small L r a W → Safe D a W)
    (h0 : Small L r a W) (h1 : Small L r a' W') :
    Joined u (D.walk 0 a W) (D.walk 1 a' W') := by
  let l := fun t => MarkedProfile.mix t a a'
  let w := fun (t : ℝ) (i : J) => MarkedProfile.mix t (W i) (W' i)
  have hl : ContDiff ℝ ∞ l := by unfold l MarkedProfile.mix; fun_prop
  have hw (i : J) : ContDiff ℝ ∞ (fun t => w t i) := by unfold w MarkedProfile.mix; fun_prop
  have hj := D.joined hf hl hw (fun _ ht => h _ _ (h0.mix h1 ht))
  have he : w 0 = W := by funext i; simp [w,MarkedProfile.mix]
  have he' : w 1 = W' := by funext i; simp [w,MarkedProfile.mix]
  simpa only [he,he',show l 0 = a by simp [l,MarkedProfile.mix],
    show l 1 = a' by simp [l,MarkedProfile.mix]] using hj

/-- Any two qualifying endpoints on the given moving system are
connected, with no fixed lower size or lower width in the theorem. -/
theorem transport (D : Data F u L) (hf : Allowed u F) (hu : IsOpen u) :
    ∃ r > (0:ℝ), ∀ a W a' W', Small L r a W → Small L r a' W' →
      Joined u (attach (F 0) (D.feet 0) (D.solids 0) a D.stop D.join D.rim W)
        (attach (F 1) (D.feet 1) (D.solids 1) a' D.stop D.join D.rim W') := by
  obtain ⟨r,hr,h⟩ := threshold D hf.regular hu
  exact ⟨r,hr,fun _ _ _ _ => interpolate D hf h⟩

end SphereQ.Tubes
end
#print axioms SphereQ.Tubes.transport
