import FingerRel
import FingerFlat
import FingerPole
import FingerPlay

/-! # Withdrawal of the finger after moving the pole across the triple -/
noncomputable section
open Set Filter Function Metric MarkedProfile
open scoped Topology ContDiff
namespace SphereQ.Finger
open Tubes (Section)
open MarkedRound (Sizes)

variable {K : Shape} {a w j t : ℝ} {p : P}

theorem small_shell (h : Sizes a w j (K.stop+a) K.rim)
    (ha : a ≤ K.radius/2) (hs : j+2*w < 2*K.width) :
    InShell K (retract a w j K.stop) := by
  have hb : Sizes a w j (K.stop+a) (2*K.width) :=
    ⟨h.pos,h.width,h.thin,h.join,h.stem,hs⟩
  refine ⟨fun t _ hp => retract_smooth h t hp,?_,?_,?_,
    _,h.rim,fun t _ _ hp => retract_flat h t hp⟩
  · intro t p hp
    exact surface_rank (lower_profile h (Tubes.clock_mem t)) _ hp
  · intro t
    exact surface_inj (lower_profile h (Tubes.clock_mem t)) _
  intro t p hp
  rcases le_total (j+2*w) ‖p‖ with hl|hl
  · rw [retract_flat h _ hl]
    exact .inr ⟨⟨K.stop_pos.le,le_rfl⟩,.inr ⟨rfl,hp⟩⟩
  let s := Real.smoothTransition t
  let z := retract a w j K.stop t p
  have hh := lower_profile hb (Tubes.clock_mem t)
  have he := (lower_rim hb s hs.le).2
  obtain ⟨hz,_,hv⟩ := surface_range hh he (hl.trans hs.le)
  change z.1 ∈ Icc (-(height a K.stop s)) K.stop at hz
  change ‖z.2‖ ≤ 2*K.width at hv
  have ht : height a K.stop s ≤ a := by
    unfold height mix
    have hm : 0 ≤ s := Real.smoothTransition.nonneg _
    nlinarith [K.stop_pos,h.pos]
  rcases le_total 0 z.1 with hq|hq
  · exact .inr ⟨⟨hq,hz.2⟩,.inl hv⟩
  left
  change z.1^2 + ‖z.2‖^2 ≤ K.radius^2
  have hq' : |z.1| ≤ K.radius/2 := by rw [abs_of_nonpos hq]; linarith [hz.1]
  have hq'' := (sq_le_sq₀ (abs_nonneg _) (by linarith [K.positive] :
    0 ≤ K.radius/2)).mpr hq'
  rw [sq_abs] at hq''
  have hr : ‖z.2‖ ≤ K.radius/2 := by linarith [K.positive,K.sizes.thin]
  nlinarith [(sq_le_sq₀ (norm_nonneg _) (by linarith [K.positive] :
    0 ≤ K.radius/2)).mpr hr]

theorem choose_scale (K : Shape) : ∃ t ∈ Ioc (0:ℝ) 1,
    t*K.radius ≤ K.radius/2 ∧ t*K.elbow+2*(t*K.width) < 2*K.width := by
  let v := 2*K.width/(K.elbow+2*K.width)
  have he : 0 < K.elbow+2*K.width := by linarith [K.jpos,K.wpos]
  have hv : 0 < v := div_pos (by linarith [K.wpos]) he
  obtain ⟨t,ht,hm⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2) hv)
  have h₁ := (lt_min_iff.mp hm).1
  have h₂ := (lt_div_iff₀ he).mp (lt_min_iff.mp hm).2
  exact ⟨t,⟨ht,by linarith⟩,by nlinarith [K.positive],by linarith⟩

variable {u : U} {f : Map} (D₀ : Data u f)

def released := D₀.plug (D₀.toShape.slide 1 ∘ D₀.initial)

def Data.support {f : Map} (K : Data u f) := K.foot '' closedBall (0:P) K.rim

theorem Data.omits {f : Map} (K : Data u f) {x : S} (he : x ∉ K.support) : ¬∃ p, K.uses x p :=
  fun ⟨p,hp,hx⟩ => he ⟨p,mem_closedBall_zero_iff.mpr hp.le,hx⟩

theorem shell_join {A : Film} (h : InShell D₀.toShape A) :
    FixedJoin u D₀.supportᶜ (D₀.plug (D₀.toShape.slide 1 ∘ A 0))
      (D₀.plug (D₀.toShape.slide 1 ∘ A 1)) := by
  have hg := h.apply (σ:=fun _ => 1) contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  refine ⟨_,hg.allowed D₀ (fun t _ hp => h.positive t hp),rfl,rfl,fun t x hx => ?_⟩
  rw [Data.play,D₀.outside _ _ (D₀.omits hx),D₀.outside _ _ (D₀.omits hx)]

theorem withdrawal_fixed : FixedJoin u D₀.supportᶜ (released D₀) f := by
  let K := D₀.toShape
  obtain ⟨t,ht,ha,hb⟩ := choose_scale K
  let s := fun r => mix (Real.smoothTransition r) 1 t
  have hs : ContDiff ℝ ∞ s :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have hr (r : ℝ) : s r ∈ Ioc (0:ℝ) 1 := by
    refine ⟨mix_pos (Tubes.clock_mem _) zero_lt_one ht.1,?_⟩
    unfold s mix
    linarith only [mul_le_mul_of_nonneg_left ht.2 (Real.smoothTransition.nonneg r)]
  have h₁ := shell_join D₀ (K.scale_shell hs hr)
  have h₂ := shell_join D₀ (small_shell (scaled_sizes K ht) ha hb)
  have h0 : s 0 = 1 := by simp [s,mix]
  have h1 : s 1 = t := by simp [s,mix]
  simp only [h0,h1,Shape.at_one] at h₁
  rw [retract_start,retract_stop] at h₂
  have he : D₀.toShape.slide 1 ∘ (fun p : P => (K.stop,p)) = fun p => (K.stop,p) :=
    funext (fun p => K.slide_ground 1 p)
  rw [he,D₀.flat] at h₂
  exact h₁.trans h₂

theorem withdrawal : Joined u (released D₀) f := (withdrawal_fixed D₀).joined

end SphereQ.Finger
end
#print axioms SphereQ.Finger.withdrawal
