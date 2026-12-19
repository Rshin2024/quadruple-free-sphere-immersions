import RouteSard

/-!
# Avoiding a target path and achieving nonzero axial speed

Vanishing of the free weight at both endpoints is of infinite order.
The two last vector parameters alter velocity independently of value at
any station in the free interval.
-/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

variable {F : Movie} {A : Curves} {m : Sites} {b t q : ℝ}

theorem away_ae (h : SmoothData F A m) (b : ℝ) {c : ℝ → Y} (hc : ContDiff ℝ ∞ c) :
    ∀ᵐ B ∂volume, ∀ i t q, t ∈ Ioo (0:ℝ) 1 → q ∈ Ioo b 1 → curve A m b B i t q ≠ c t := by
  apply ae_all_iff.mpr
  intro i
  let f := fun z : (ℝ × ℝ) × Param => curve A m b z.2 i z.1.1 z.1.2 - c z.1.1
  have hs : ContDiff ℝ ∞ f :=
    ((smooth_curve h b i).comp (f:=Prod.swap) (contDiff_snd.prodMk contDiff_fst)).sub
      (hc.comp contDiff_fst.fst)
  have hd : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ Y := by simp [Y,Module.finrank_prod]
  filter_upwards [avoid hs hd] with B hB
  intro t q ht hq hn
  refine hB (t,q) ?_ (sub_eq_zero.mpr hn)
  intro v
  obtain ⟨D,_,he⟩ := prescribe_one m ht i hq v
  refine ⟨D,?_⟩
  intro E s
  have hr := curve_add A m b t E D s (i,q)
  rw [he] at hr
  unfold val at hr
  change curve A m b (E+s • D) i t q - c t = curve A m b E i t q - c t + s • v
  rw [hr]
  abel

theorem smooth_speed (h : SmoothData F A m) (b : ℝ) (i : J) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Param => deriv (curve A m b z.2 i z.1.1) z.1.2) := by
  let g := fun z : Param × ℝ × ℝ => curve A m b z.1 i z.2.1 z.2.2
  have hg : ContDiff ℝ ∞ g := smooth_curve h b i
  have heq (z : (ℝ × ℝ) × Param) :
      deriv (curve A m b z.2 i z.1.1) z.1.2 = fderiv ℝ g z.swap (0,0,1) := by
    have hw : HasDerivAt (fun q : ℝ => (z.2,z.1.1,q)) (0,0,1) z.1.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hl := (hg.differentiable (by simp) z.swap).hasFDerivAt.comp_hasDerivAt_of_eq
      z.1.2 hw rfl
    exact hl.deriv
  simp_rw [heq]
  exact (((hg.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).comp
    (f:=Prod.swap) (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const)

def tilt (q : ℝ) (v : Y) : Param := (0,0,v,-(q • v))

theorem tilt_formula (A : Curves) (m : Sites) (b t : ℝ) (B : Param) (i : J)
    (q : ℝ) (v : Y) (s : ℝ) :
    curve A m b (B+s • tilt q v) i t =
      fun u => curve A m b B i t u +
        s • (cutoff t • (freeWeight b u • (u • v - q • v))) := by
  funext u
  have hv := curve_add A m b t B (tilt q v) s (i,u)
  simpa only [val,adjust,tilt,zero_apply,smul_zero,zero_add,sub_eq_add_neg]
    using hv

theorem tilt_deriv (h : SmoothData F A m) (b t : ℝ) (B : Param) (i : J)
    (q : ℝ) (v : Y) (s : ℝ) :
    deriv (curve A m b (B+s • tilt q v) i t) q =
      deriv (curve A m b B i t) q + s • (cutoff t • (freeWeight b q • v)) := by
  have hs : ContDiff ℝ ∞ (curve A m b B i t) :=
    (smooth_slice h b i B).comp (f:=fun u => (t,u)) (contDiff_const.prodMk contDiff_id)
  have hg : HasDerivAt (fun u : ℝ => u • v - q • v) v q :=
    (((hasDerivAt_id' q).smul_const v).sub_const (q • v)).congr_deriv (one_smul _ _)
  have hd := (((weight_smooth b).differentiable (by simp) q).hasDerivAt).smul hg
  have hx : HasDerivAt (fun u => freeWeight b u • (u • v - q • v)) (freeWeight b q • v) q :=
    hd.congr_deriv (by simp)
  have hu := (hs.differentiable (by simp) q).hasDerivAt.add
    ((hx.const_smul (cutoff t)).const_smul s)
  rw [tilt_formula]
  exact hu.deriv

theorem speed_ae (h : SmoothData F A m) (b : ℝ) :
    ∀ᵐ B ∂volume, ∀ i t q, t ∈ Ioo (0:ℝ) 1 → q ∈ Ioo b 1 →
      deriv (curve A m b B i t) q ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hd : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ Y := by simp [Y,Module.finrank_prod]
  filter_upwards [avoid (smooth_speed h b i) hd] with B hB
  intro t q ht hq
  apply hB (t,q)
  intro v
  refine ⟨tilt q ((freeWeight b q)⁻¹ • ((cutoff t)⁻¹ • v)),?_⟩
  intro E s
  dsimp only
  rw [tilt_deriv h,smul_inv_smul₀ (weight_pos hq).ne', smul_inv_smul₀ (cutoff_pos ht).ne']

end SphereQ.Route
end
#print axioms SphereQ.Route.speed_ae
#print axioms SphereQ.Route.away_ae
