import MorinCylinder
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Injectivity of the cylinder differential -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


variable {t u v h a b c : ℝ} {z : Y} {f : ℝ → Y}

theorem cylinder_kernel (hc : u^2 + v^2 = 1) (ht : u*a + v*b = 0)
    (h₁ : (1-h)*a - c*u = 0) (h₂ : (1+h)*b + c*v = 0)
    (h₃ : h*(a*v+u*b)+c*u*v = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let s := u*b-v*a
  have ha : a = -v*s := by unfold s; linear_combination u*ht - a*hc
  have hb : b = u*s := by unfold s; linear_combination v*ht - b*hc
  have hx : (h*u^2-v^2)*s = 0 := by
    rw [ha] at h₁
    rw [ha,hb] at h₃
    linear_combination h₃ + v*h₁
  have hy : (-u^2-h*v^2)*s = 0 := by
    rw [hb] at h₂
    rw [ha,hb] at h₃
    linear_combination h₃ - u*h₂
  have h0 : (1+h^2)*s=0 := by
    linear_combination (h-1)*hx - (1+h)*hy - ((1+h^2)*s)*hc
  have hs := (mul_eq_zero.mp h0).resolve_left (by positivity)
  rw [hs,mul_zero] at ha hb
  refine ⟨ha,hb,?_⟩
  rw [ha] at h₁
  rw [hb] at h₂
  linear_combination -u*h₁ + v*h₂ - c*hc

def ruledD (p w : Y) (r : ℝ) : Y :=
  ((1-p.2.2)*w.1-w.2.2*p.1,
   (1+p.2.2)*w.2.1+w.2.2*p.2.1,
   (2*(w.1*p.2.1+p.1*w.2.1)+r)*p.2.2+2*p.1*p.2.1*w.2.2)

theorem ruled_deriv {w : Y} {r : ℝ} {σ : ℝ → ℝ}
    (hf : HasDerivAt f w t) (hs : HasDerivAt σ r t) (h0 : σ t = 0) :
    HasDerivAt (fun t => ruled (σ t) (f t)) (ruledD (f t) w r) t := by
  have hu : HasDerivAt (fun r => (f r).1) w.1 t := hf.fst
  have hv : HasDerivAt (fun r => (f r).2.1) w.2.1 t := hf.snd.fst
  have hh : HasDerivAt (fun r => (f r).2.2) w.2.2 t := hf.snd.snd
  have h1 := (hh.const_sub (1:ℝ)).mul hu
  have h2 := (hh.const_add (1:ℝ)).mul hv
  have h3 := (((hu.const_mul 2).mul hv).add hs).mul hh
  apply HasDerivAt.prodMk
  · exact h1.congr_deriv (by ring)
  apply HasDerivAt.prodMk
  · exact h2.congr_deriv (by ring)
  exact h3.congr_deriv (by simp only [Pi.add_apply,Pi.mul_apply,h0]; ring)

theorem tangent {w : Y} (hf : HasDerivAt f w t)
    (hc : ∀ᶠ t in 𝓝 t, Cylinder (f t)) :
    (f t).1*w.1 + (f t).2.1*w.2.1 = 0 := by
  have hu : HasDerivAt (fun r => (f r).1) w.1 t := hf.fst
  have hv : HasDerivAt (fun r => (f r).2.1) w.2.1 t := hf.snd.fst
  have hd := (hu.pow 2).add (hv.pow 2)
  have he : (fun s => (f s).1^2+(f s).2.1^2) =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := hc
  have hh := hd.unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he)
  norm_num at hh
  linarith

theorem ruled_kernel {p w : Y} (hp : Cylinder p)
    (ht : p.1*w.1 + p.2.1*w.2.1 = 0) (h : ruledD p w 0 = 0) : w = 0 := by
  have h₁ : (1-p.2.2)*w.1-w.2.2*p.1 = 0 := congrArg Prod.fst h
  have h₂ : (1+p.2.2)*w.2.1+w.2.2*p.2.1 = 0 := congrArg (fun x : Y => x.2.1) h
  have h₃ : (2*(w.1*p.2.1+p.1*w.2.1)+0)*p.2.2+2*p.1*p.2.1*w.2.2 = 0 :=
    congrArg (fun x : Y => x.2.2) h
  obtain ⟨ha,hb,hc⟩ := cylinder_kernel hp ht h₁ h₂ (by linarith)
  exact Prod.ext ha (Prod.ext hb hc)

end SphereQ.Morin
end
