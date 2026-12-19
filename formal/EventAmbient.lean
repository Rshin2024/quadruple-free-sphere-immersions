import EventExtension

/-!
# A time-preserving global coordinate change for a transverse event

Both directions are smooth jointly in space and time. On the event
neighbourhood the equations and coorientations are unchanged.
-/

noncomputable section
open Filter MarkedDisks
open scoped ContDiff Topology
namespace ChartMovie.Crossing

structure Ambient (χ ψ : World → Pt) : Prop where
  smooth : ContDiff ℝ ∞ χ
  inv_smooth : ContDiff ℝ ∞ ψ
  left : ∀ t x, ψ (t, χ (t,x)) = x
  right : ∀ t x, χ (t, ψ (t,x)) = x

variable {G : World → Levels} {χ ψ : World → Pt} {ε a : Fin 3 → ℝ} {σ : ℝ}

theorem Ambient.symm (h : Ambient χ ψ) : Ambient ψ χ :=
  ⟨h.inv_smooth,h.smooth,h.right,h.left⟩

theorem Ambient.bijective (h : Ambient χ ψ) (t : ℝ) :
    Function.Bijective (fun x => χ (t,x)) :=
  ⟨Function.LeftInverse.injective (g := fun x => ψ (t,x)) (h.left t),
    Function.RightInverse.surjective (g := fun x => ψ (t,x)) (h.right t)⟩

theorem Ambient.rank (h : Ambient χ ψ) (t : ℝ) (x : Pt) :
    Function.Injective (fderiv ℝ (fun y => χ (t,y)) x) := by
  let f := fun y => χ (t,y)
  let g := fun y => ψ (t,y)
  have hf : ContDiff ℝ ∞ f := h.smooth.comp (f := fun y => (t,y))
    (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g := h.inv_smooth.comp (f := fun y => (t,y))
    (contDiff_const.prodMk contDiff_id)
  have hid : g ∘ f = id := funext (h.left t)
  have hd := fderiv_comp x (hg.differentiable (by simp) (f x)) (hf.differentiable (by simp) x)
  rw [hid, fderiv_id] at hd
  exact Function.LeftInverse.injective (g := ⇑(fderiv ℝ g (f x)))
    (fun v => DFunLike.congr_fun hd.symm v)

theorem NormalForm.extend (h : NormalForm G χ ε a σ) :
    ∃ χ' ψ, Ambient χ' ψ ∧ NormalForm G χ' ε a σ ∧ χ' =ᶠ[𝓝 0] χ := by
  have hz : liftSpace χ 0 = 0 := Prod.ext rfl h.zero
  have hs : Smooth0 (liftSpace χ) := by
    filter_upwards [h.smooth] with w hw
    exact contDiffAt_fst.prodMk hw
  obtain ⟨A,hA⟩ := derivative_equiv hs.at_zero h.rank rfl
  obtain ⟨F,B,hF,hFs,hBs,hl,hr,_,ht⟩ := extension hs hz hA
  have htF (w : World) : (F w).1 = w.1 :=
    ht (ContinuousLinearMap.fst ℝ ℝ Pt) (fun _ => rfl) w
  have htB (w : World) : (B w).1 = w.1 :=
    (htF (B w)).symm.trans (congrArg Prod.fst (hr w))
  let χ' := fun w => (F w).2
  let ψ := fun w => (B w).2
  have he : liftSpace χ' = F := funext fun w => Prod.ext (htF w).symm rfl
  have hb : liftSpace ψ = B := funext fun w => Prod.ext (htB w).symm rfl
  have he' : χ' =ᶠ[𝓝 0] χ := by
    filter_upwards [hF] with w hw
    exact congrArg Prod.snd hw
  refine ⟨χ', ψ, ⟨hFs.snd,hBs.snd,?_,?_⟩,
    ⟨h.signs,h.fourth,(Eventually.self_of_nhds he').trans h.zero,
      Eventually.of_forall fun _ => hFs.snd.contDiffAt,?_,?_⟩, he'⟩
  · intro t x
    change (B (liftSpace χ' (t,x))).2 = x
    rw [he,hl]
  · intro t x
    change (F (liftSpace ψ (t,x))).2 = x
    rw [hb,hr]
  · rw [he,hF.fderiv_eq]
    exact h.rank
  · filter_upwards [he',h.planes] with w hw hw'
    unfold Equations
    rw [hw]
    exact hw'

theorem ambient_normal_form (hg : Transverse G) (hε : signOK ε) :
    ∃ H χ ψ, Inverse0 G H ∧ (∀ i, coefficient (physicalTime H) i ≠ 0) ∧
      NormalForm G χ ε (signs H ε) (side H 3) ∧ Ambient χ ψ := by
  obtain ⟨H,χ,_,h,hn,hχ,_⟩ := simultaneous_normal_form hg hε
  obtain ⟨χ',ψ,ha,hχ',_⟩ := hχ.extend
  exact ⟨H,χ',ψ,h,hn,hχ',ha⟩

end ChartMovie.Crossing
end

#print axioms ChartMovie.Crossing.ambient_normal_form
