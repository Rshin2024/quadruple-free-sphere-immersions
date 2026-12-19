import LoopSquare

/-!
# Smooth squares of regular movies
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops

variable {A B C : Family} {H : Params → Fibre} {F G : Movie}

variable {J K : Params → Map} {U : Movie}

theorem Equiv_end (h : Equivalent F G) : F 0 = G 0 ∧ F 1 = G 1 := by
  obtain ⟨J,h⟩ := h
  exact ⟨(h.start 1).symm.trans (h.right 0),(h.finish 1).symm.trans (h.right 1)⟩

theorem Equivalent.symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨h0,h1⟩ := Equiv_end h
  obtain ⟨J,h⟩ := h
  have hs : ContMDiff Box Box ∞ (fun z : Params × S => ((1-z.1.1,z.1.2),z.2)) :=
    ((contMDiff_const.sub (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
  refine ⟨fun z => J (1-z.1,z.2),h.smooth.comp hs,fun _ => h.rank _,?_,?_,?_,?_⟩
  · intro t;simpa using h.right t
  · intro t;simpa using h.left t
  · exact fun _ => (h.start _).trans h0
  · exact fun _ => (h.finish _).trans h1

theorem Equivalent.trans (h : Equivalent F G) (h' : Equivalent G U) : Equivalent F U := by
  obtain ⟨h0,h1⟩ := Equiv_end h
  obtain ⟨J,h⟩ := h
  obtain ⟨K,h'⟩ := h'
  let L := fun z : Params => paste (fun s => J (s,z.2)) (fun s => K (s,z.2)) z.1
  have hc {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) : ContMDiff Box Box ∞
      (fun z : Params × S => ((α z.1.1,z.1.2),z.2)) :=
    ((hα.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
  refine ⟨L,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rcases lt_or_ge z.1.1 (5/8) with hs|hs
    · apply (h.smooth.comp (hc early_smooth) z).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.fst.continuousAt (x:=z)).eventually (gt_mem_nhds hs)] with w hw
      exact congrFun (paste_left (f:=fun s => J (s,w.1.2)) (g:=fun s => K (s,w.1.2))
        ((h.right _).trans (h'.left _).symm) hw) _
    apply (h'.smooth.comp (hc late_smooth) z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.fst.continuousAt (x:=z)).eventually
      (lt_mem_nhds (by linarith : 1/2 < z.1.1))] with w hw
    exact congrFun (if_neg (show ¬ w.1.1 ≤ 1/2 from hw.not_ge)) _
  · intro z; unfold L paste;split
    · exact h.rank _
    · exact h'.rank _
  · intro t; simp [L,h.left]
  · intro t; simp [L,h'.right]
  · intro s;unfold L paste;split
    · exact h.start _
    · exact (h'.start _).trans h0.symm
  · intro s;unfold L paste;split
    · exact h.finish _
    · exact (h'.finish _).trans h1.symm

theorem retime (hf : Regular F) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (h0 : r 0 = 0) (h1 : r 1 = 1) : Equivalent F (F ∘ r) := by
  let g := fun z : Params => (1-z.1)*z.2 + z.1*r z.2
  have hg : ContMDiff Square 𝓘(ℝ,ℝ) ∞ g :=
    ((contMDiff_const.sub contMDiff_fst).smul contMDiff_snd).add
      (contMDiff_fst.smul (hr.contMDiff.comp contMDiff_snd))
  refine ⟨F ∘ g,hf.1.comp ((hg.comp contMDiff_fst).prodMk contMDiff_snd),
    fun _ => hf.2 _,?_,?_,?_,?_⟩
  · intro t;simp [g]
  · intro t;simp [g]
  · intro s;simp [g,h0]
  · intro s;simp [g,h1]

theorem realized_equiv (hf : Regular F) (hg : Regular G)
    (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h : Rel (slopes F) (slopes G)) :
    Equivalent F G :=
  ((retime hf smoothStep.smooth smoothStep.zero smoothStep.one).trans
    (relative_square hf hg h0 h1 h)).trans
    (retime hg smoothStep.smooth smoothStep.zero smoothStep.one).symm

theorem gradient_smooth₂ (hf : ContMDiff Box 𝓘(ℝ,Y) ∞ (uncurry J)) :
    ContMDiff Box 𝓘(ℝ,Mat) ∞ (fun z : Params × S => gradient (J z.1) z.2) := by
  let G := fun z : Params × V => vector (J z.1 (radial z.2))
  let arg := fun z : Params × S => (z.1,unit z.2)
  have hg (z : Params × S) : ContDiffAt ℝ ∞ G (arg z) := by
    have h₁ : ContMDiff 𝓘(ℝ,Params × V) Square ∞ Prod.fst :=
      (contDiff_fst.comp contDiff_fst).contMDiff.prodMk
        (contDiff_snd.comp contDiff_fst).contMDiff
    have h₂ : ContMDiff 𝓘(ℝ,Params × V) 𝓘(ℝ,V) ∞ Prod.snd := contDiff_snd.contMDiff
    have hr := (radial_smooth z.2).comp (arg z) (f:=Prod.snd) (h₂ (arg z))
    exact ((vector.contMDiff.comp hf) _ |>.comp (arg z) ((h₁ _).prodMk hr)).contDiffAt
  have hh : ContMDiff Box 𝓘(ℝ,Params × V) ∞ arg :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk_space
      (contMDiff_snd.comp contMDiff_fst)).prodMk_space (unit_smooth.comp contMDiff_snd)
  have hs : ContMDiff Box 𝓘(ℝ,(Params × V) →L[ℝ] V) ∞ (fderiv ℝ G ∘ arg) :=
    fun z => ((hg z).fderiv_right (by simp)).contMDiffAt.comp z (hh z)
  have he (z : Params × S) : gradient (J z.1) z.2 =
      (fderiv ℝ G (arg z)).comp (vertical Params) := by
    have hj : HasFDerivAt (fun v => (z.1,v)) (vertical Params) (unit z.2) :=
      (hasFDerivAt_const z.1 _).prodMk (hasFDerivAt_id _)
    exact (((hg z).differentiableAt (by simp)).hasFDerivAt.comp (unit z.2) (f:=Prod.mk z.1) hj).fderiv
  simp_rw [he]
  exact hs.clm_comp contMDiff_const

theorem Equivalent.related (h : Equivalent F G) : Rel (slopes F) (slopes G) := by
  obtain ⟨J,h⟩ := h
  refine ⟨fun p => derivative (J p),?_,fun p => derivative_mono (h.rank p),?_,?_,?_,?_⟩
  · rw [show (fun p => derivative (J p)) = (fun p => fromMat (gradient (J p))) from
      funext (fun p => (gradient_eq (h.rank p)).symm)]
    exact from_smooth₂ (gradient_smooth₂ h.smooth)
  · exact fun t => congrArg derivative (h.left t)
  · exact fun t => congrArg derivative (h.right t)
  · exact fun s => congrArg derivative (h.start s)
  · exact fun s => congrArg derivative (h.finish s)

end SphereQ.Loops
end
#print axioms SphereQ.Loops.realized_equiv
