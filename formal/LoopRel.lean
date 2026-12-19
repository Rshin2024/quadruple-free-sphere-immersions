import LoopJets

/-!
# Formal paths relative to the two endpoint derivatives

The only equivalences used are actual smooth squares of bundle
monomorphisms on the sphere. Endpoint equality is as tangent maps,
so the behavior of any chosen extension on a radial vector is free.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops

variable {A B C : Family} {H : Params → Fibre} {F G : Movie}

structure Field (A : Family) : Prop where
  reg : smooth A
  inj : ∀ t, mono (A t)

structure SquareOf (A B : Family) (H : Params → Fibre) : Prop where
  reg : smooth₂ H
  inj : ∀ z, mono (H z)
  left : ∀ t, H (0,t) = A t
  right : ∀ t, H (1,t) = B t
  start : ∀ s, H (s,0) = A 0
  finish : ∀ s, H (s,1) = A 1

def Rel (A B : Family) : Prop := ∃ H, SquareOf A B H

theorem Rel.eq_start (h : Rel A B) : A 0 = B 0 :=
  let ⟨_,he⟩ := h
  (he.start 1).symm.trans (he.right 0)
theorem Rel.eq_finish (h : Rel A B) : A 1 = B 1 :=
  let ⟨_,he⟩ := h
  (he.finish 1).symm.trans (he.right 1)

theorem Rel.source (h : Rel A B) : Field A := by
  obtain ⟨H,h⟩ := h
  rw [← show (fun t => H (0,t)) = A from funext h.left]
  exact ⟨smooth₂_left h.reg 0,fun t => h.inj _⟩

theorem Rel.target (h : Rel A B) : Field B := by
  obtain ⟨H,h⟩ := h
  rw [← show (fun t => H (1,t)) = B from funext h.right]
  exact ⟨smooth₂_left h.reg 1,fun t => h.inj _⟩

theorem Field.refl (h : Field A) : Rel A A :=
  ⟨fun z => A z.2,smooth_up h.reg contMDiff_snd,fun z => h.inj z.2,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Rel.symm (h : Rel A B) : Rel B A := by
  have h0 := h.eq_start
  have h1 := h.eq_finish
  obtain ⟨H,h⟩ := h
  have hs : ContMDiff Square Square ∞ (fun z : Params => (1-z.1,z.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun z => H (1-z.1,z.2), smooth₂_comp h.reg hs, fun z => h.inj _,?_,?_,?_,?_⟩
  · intro t;simpa using h.right t
  · intro t;simpa using h.left t
  · exact fun s => (h.start _).trans h0
  · exact fun s => (h.finish _).trans h1

def paste {X : Type} (f g : ℝ → X) (s : ℝ) :=
  if s ≤ 1/2 then f (smoothStep (2*s)) else g (smoothStep (2*s-1))

theorem paste_left {X : Type} {f g : ℝ → X} {s : ℝ} (he : f 1 = g 0) (hs : s < 5/8) :
    paste f g s = f (smoothStep (2*s)) := by
  unfold paste
  split
  · rfl
  · rw [smoothStep.of_lt (by linarith : 2*s-1 < 1/4),
      smoothStep.of_gt (by linarith : 3/4 < 2*s),he]

@[simp] theorem paste_zero {X : Type} (f g : ℝ → X) : paste f g 0 = f 0 := by
  norm_num [paste,smoothStep.zero]

@[simp] theorem paste_one {X : Type} (f g : ℝ → X) : paste f g 1 = g 1 := by
  norm_num [paste,smoothStep.one]

def along (H J : Params → Fibre) (z : Params) :=
  paste (fun s => H (s,z.2)) (fun s => J (s,z.2)) z.1

def early (t : ℝ) := smoothStep (2*t)
def late (t : ℝ) := smoothStep (2*t-1)
theorem early_smooth : ContDiff ℝ ∞ early := smoothStep.smooth.comp (contDiff_const.mul contDiff_id)
theorem late_smooth : ContDiff ℝ ∞ late :=
  smoothStep.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem along_reg {J : Params → Fibre} (hH : smooth₂ H) (hJ : smooth₂ J)
    (he : ∀ t, H (1,t) = J (0,t)) : smooth₂ (along H J) := by
  intro z
  rcases lt_or_ge z.1.1 (5/8) with h|h
  · have h₁ := smooth₂_comp hH (r:=fun w => (early w.1,w.2))
      ((early_smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    apply (h₁ z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.fst.continuousAt (x:=z)).eventually (gt_mem_nhds h)] with w hw
    change packet (paste (fun s => H (s,w.1.2)) (fun s => J (s,w.1.2)) w.1.1) _ = _
    rw [paste_left (he w.1.2) hw]
    rfl
  have h₂ := smooth₂_comp hJ (r:=fun w => (late w.1,w.2))
    ((late_smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  apply (h₂ z).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.fst.continuousAt (x:=z)).eventually
    (lt_mem_nhds (by linarith : 1/2 < z.1.1))] with w hw
  rw [along,paste,if_neg (not_le.mpr hw)]
  rfl

theorem Rel.trans (h : Rel A B) (h' : Rel B C) : Rel A C := by
  have h0 := h.eq_start
  have h1 := h.eq_finish
  obtain ⟨H,h⟩ := h
  obtain ⟨J,h'⟩ := h'
  refine ⟨along H J,along_reg h.reg h'.reg (fun t => (h.right t).trans (h'.left t).symm),
    ?_,?_,?_,?_,?_⟩
  · intro z;unfold along paste;split
    · exact h.inj _
    · exact h'.inj _
  · intro t; simp [along,h.left]
  · intro t; simp [along,h'.right]
  · intro s
    unfold along paste
    split
    · exact h.start _
    · exact (h'.start _).trans h0.symm
  · intro s
    unfold along paste
    split
    · exact h.finish _
    · exact (h'.finish _).trans h1.symm

theorem Field.retime (h : Field A) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Rel A (A ∘ φ) := by
  let r := fun z : Params => (1-z.1)*z.2 + z.1*φ z.2
  have hr : ContMDiff Square 𝓘(ℝ,ℝ) ∞ r :=
    ((contMDiff_const.sub contMDiff_fst).smul contMDiff_snd).add
      (contMDiff_fst.smul (hφ.contMDiff.comp contMDiff_snd))
  refine ⟨A ∘ r,smooth_up h.reg hr,fun z => h.inj _,?_,?_,?_,?_⟩
  · intro t;simp [r]
  · intro t;simp [r]
  · intro s;simp [r,h0]
  · intro s;simp [r,h1]

theorem Rel.retime (h : Rel A B) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Rel (A ∘ φ) (B ∘ φ) :=
  ((h.source.retime hφ h0 h1).symm.trans h).trans (h.target.retime hφ h0 h1)

theorem Rel.matrices {K : Params × S → Mat} (hs : ContMDiff Box 𝓘(ℝ,Mat) ∞ K)
    (hi : ∀ z : Params, BundleMono (fun x => K (z,x)))
    (hl : ∀ t, fromMat (fun x => K ((0,t),x)) = A t)
    (hr : ∀ t, fromMat (fun x => K ((1,t),x)) = B t)
    (h0 : ∀ s, fromMat (fun x => K ((s,0),x)) = A 0)
    (h1 : ∀ s, fromMat (fun x => K ((s,1),x)) = A 1) : Rel A B :=
  ⟨_,from_smooth₂ hs,fun z => from_mono (hi z),hl,hr,h0,h1⟩

theorem actual (h : Regular F) : Field (slopes F) :=
  ⟨slopes_smooth h,fun t => derivative_mono (h.2 t)⟩

end SphereQ.Loops
end
