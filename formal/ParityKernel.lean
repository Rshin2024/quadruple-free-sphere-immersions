import ParityLine

/-! # Each moving radial preimage gives a trace tangent vector -/
noncomputable section
open Set Filter Function Metric ChartMovie.Crossing
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops
open GP (tangent traceIn trace_smooth)

variable {F G M : Movie} {p v : V} {t a : ℝ} {y w : Y}

theorem tangent_line (hf : Regular F) (hp : ‖p‖ = 1)
    (h₁ : HasDerivAt (fun s => ‖line p v s‖^2 - 1) 0 0)
    (h₂ : HasDerivAt
      (fun s => F (line t a s) (radial (line p v s)) - line y w s) 0 0) :
    ∃ u : P, tangent F t (radial p) (a,u) = (a,w) ∧ (u = 0 → v = 0) := by
  have hn : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have he : HasDerivAt (fun s => F (line t a s) (radial (line p v s))) w 0 := by
    simpa only [Pi.add_def,sub_add_cancel,zero_add] using h₂.add (line_deriv y w 0)
  let c := fun s => (line t a s,localPoint p v s)
  have hc : HasDerivAt c (a,deriv (localPoint p v) 0) 0 :=
    (line_deriv t a 0).prodMk ((localPoint_smooth hn v).differentiableAt (by simp)).hasDerivAt
  have h₀ : c 0 = (t,0) := Prod.ext (line_zero _ _) (localPoint_zero _ _)
  have hd := ((trace_smooth hf.1 (radial p)).differentiable (by simp)
    (t,0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h₀.symm
  refine ⟨_,hd.unique ?_,detect hp h₁⟩
  apply ((line_deriv t a 0).prodMk he).congr_of_eventuallyEq
  filter_upwards [localPoint_germ hn v] with s hs
  exact Prod.ext rfl (congrArg (F (line t a s)) hs)

variable {H : Sheet} {z d : E} {s : ℝ}

theorem norm_one (he : residual H z = 0) (i : Fin 4) : ‖z.2.2.1 i‖ = 1 := by
  have hh : ‖z.2.2.1 i‖^2 - 1 = 0 := congrArg Prod.fst (congrFun he i)
  nlinarith [norm_nonneg (z.2.2.1 i)]

theorem kernel_lines (hd : Deformation F G H)
    (hz : z ∈ region) (he : residual H z = 0) (hm : Regular M)
    (hs : ∀ t, H (z.1,t) = M t) (hv : fderiv ℝ (residual H) z d = 0) (h₀ : d.1 = 0)
    (i : Fin 4) : ∃ u : P, tangent M z.2.1 (nodes z i) (d.2.1,u) = (d.2.1,d.2.2.2) ∧
      (u = 0 → d.2.2.1 i = 0) := by
  have hR := (smooth_residual hd).contDiffAt (open_region.mem_nhds hz)
  have h := (hR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv z d 0) (line_zero _ _).symm
  rw [hv] at h
  let π := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ × Y) i
  have h' := π.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  rw [map_zero] at h'
  have h₁ := HasFDerivAt.hasDerivAt h'.fst
  have h₂ := HasFDerivAt.hasDerivAt h'.snd
  apply tangent_line hm (norm_one he i)
  · exact h₁.congr_deriv (by simp)
  apply (h₂.congr_deriv (show _ = (0:Y) by simp)).congr_of_eventuallyEq
  filter_upwards with r
  change M (line _ _ r) (radial (line _ _ r)) - line _ _ r =
    H (line z.1 d.1 r,line z.2.1 d.2.1 r) (radial (line (z.2.2.1 i) (d.2.2.1 i) r)) -
      line z.2.2.2 d.2.2.2 r
  rw [h₀,show line z.1 0 r = z.1 by simp [line],hs]

end SphereQ.Parity
end
#print axioms SphereQ.Parity.kernel_lines
