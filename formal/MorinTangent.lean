import MorinIdentity

/-! # Tangent-vector tests for the compactified map -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin


def OnSphere (p : Y) := radiusSq p + p.2.2^2 = 1

variable {p v : Y} {f : ℝ → Y} {t : ℝ}

theorem OnSphere.ne (h : OnSphere p) : p ≠ 0 := by
  intro he
  simp [OnSphere,radiusSq,he] at h

theorem OnSphere.axis_ne (h : OnSphere p) (hs : radiusSq p = 0) : p.2.2 ≠ 0 := by
  intro he
  simp [OnSphere,hs,he] at h

theorem radial_velocity (hf : HasDerivAt f v t)
    (hs : ∀ᶠ r in 𝓝 t, OnSphere (f r)) :
    HasDerivAt (radiusSq ∘ f) (-2*(f t).2.2*v.2.2) t := by
  have ht : HasDerivAt (fun r => (f r).2.2) v.2.2 t := hf.snd.snd
  have h : radiusSq ∘ f =ᶠ[𝓝 t] fun r => 1 - (f r).2.2^2 :=
    hs.mono (fun _ h => eq_sub_of_add_eq h)
  exact (((ht.pow 2).const_sub 1).congr_deriv (by ring)).congr_of_eventuallyEq h

theorem radius_near (hf : HasDerivAt f v t) (h : 0 < radiusSq (f t)) :
    ∀ᶠ s in 𝓝 t, 0 < radiusSq (f s) :=
  (radius_smooth.continuous.continuousAt.comp hf.continuousAt).eventually (lt_mem_nhds h)

theorem cyl_kernel (hf : HasDerivAt f v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere (f s))
    (h : 0 < radiusSq (f t)) (hz : HasDerivAt (cyl ∘ f) 0 t) : v = 0 := by
  have hn := radius_near hf h
  have hr := radial_velocity hf hs
  have hu : HasDerivAt (fun s => (f s).1) v.1 t := hf.fst
  have hw : HasDerivAt (fun s => (f s).2.1) v.2.1 t := hf.snd.fst
  have ht : HasDerivAt (fun s => (f s).2.2) v.2.2 t := hf.snd.snd
  have hq : HasDerivAt (fun s => (cyl (f s)).2.2) 0 t := hz.snd.snd
  have hv : v.2.2 = 0 := by
    have he : (fun s => (16/15:ℝ)*(f s).2.2) =ᶠ[𝓝 t]
        (fun s => (cyl (f s)).2.2) * (radiusSq ∘ f) := by
      filter_upwards [hn] with s h'
      exact (div_mul_cancel₀ (height (f s)) h'.ne').symm
    have h1 := (ht.const_mul (16/15)).unique ((hq.mul hr).congr_of_eventuallyEq he)
    simp only [cyl,height,comp_apply,zero_mul,zero_add] at h1
    field_simp at h1
    have h2 : (radiusSq (f t)+2*(f t).2.2^2)*v.2.2 = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  rw [hv,mul_zero] at hr
  have hsq := hr.sqrt h.ne'
  have h1 : HasDerivAt (fun s => (cyl (f s)).1) 0 t := hz.fst
  have h2 : HasDerivAt (fun s => (cyl (f s)).2.1) 0 t := hz.snd.fst
  have h3 : (fun s => (f s).1) =ᶠ[𝓝 t]
      (fun s => (cyl (f s)).1) * (fun s => Real.sqrt ((radiusSq ∘ f) s)) := by
    filter_upwards [hn] with s h'
    exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr h').ne').symm
  have h4 : (fun s => (f s).2.1) =ᶠ[𝓝 t]
      (fun s => (cyl (f s)).2.1) * (fun s => Real.sqrt ((radiusSq ∘ f) s)) := by
    filter_upwards [hn] with s h'
    exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr h').ne').symm
  exact Prod.ext (by simpa using hu.unique ((h1.mul hsq).congr_of_eventuallyEq h3))
    (Prod.ext (by simpa using hw.unique ((h2.mul hsq).congr_of_eventuallyEq h4)) hv)

theorem off_kernel (hf : HasDerivAt f v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere (f s))
    (h : 0 < radiusSq (f t)) (hz : HasDerivAt (halfway 0 ∘ f) 0 t) : v = 0 := by
  let c := cyl ∘ f
  let w := fderiv ℝ cyl (f t) v
  have hd : HasDerivAt c w t :=
    ((cyl_smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hf
  have he := ruled_deriv hd (hasDerivAt_const t (0:ℝ)) rfl
  have dd := (wrap_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t he
  have hi : halfway 0 ∘ f =ᶠ[𝓝 t] wrap ∘ fun s => ruled 0 (c s) :=
    (radius_near hf h).mono (fun _ hn => halfway_eq _ hn)
  have hi' := (dd.congr_of_eventuallyEq hi).unique hz
  have hr : ruledD (c t) w 0 = 0 := wrap_rank _ (hi'.trans (map_zero _).symm)
  have h4 : ∀ᶠ s in 𝓝 t, Cylinder (c s) :=
    (radius_near hf h).mono (fun _ hn => cylinder_mem hn)
  have hw := ruled_kernel (cylinder_mem h) (tangent hd h4) hr
  exact cyl_kernel hf hs h (hw ▸ hd)

end SphereQ.Morin
end
