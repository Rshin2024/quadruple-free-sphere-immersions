import GPIncidence
import Routing

/-!
# Relative general position for tube cores

Move the original surface and the cores together. A finite-dimensional
parameter controls the old values at any five distinct source points.
Independent parameters control the free interior of each arc. The
perturbations vanish at the two ends in time, on a prescribed interval
of initial straight germs, and match the moving foot at the other end.
-/

noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Route
open GP

abbrev J := Fin 4
abbrev Curves := J → ℝ → ℝ → Y
abbrev Sites := J → ℝ → S
abbrev Param := Coeff × Coeff × Y × Y
abbrev Arc := J × ℝ

def arcPoint (z : Arc) : S :=
  SphereQ.param anchor (WithLp.toLp 2 ![(z.1.val : ℝ),z.2])

theorem arcPoint_inj : Injective arcPoint := by
  intro u v h
  have ht : ∀ z : P, z ∈ (chartAt P anchor).target :=
    fun z => by rw [param_target];exact mem_univ _
  have h' := (chartAt P anchor).symm.injOn (ht _) (ht _) h
  have hi : (u.1.val : ℝ) = v.1.val := congrArg (fun p : P => p 0) h'
  exact Prod.ext (Fin.ext (by exact_mod_cast hi)) (congrArg (fun p : P => p 1) h')

def axial : ℝ →L[ℝ] P :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

theorem arcPoint_curve (i : J) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (fun q => arcPoint (i,q)) := by
  let w : P := EuclideanSpace.single 0 (i.val : ℝ)
  have he : (fun q => arcPoint (i,q)) = param anchor ∘ (fun q => w + axial q) := by
    funext q
    apply congrArg (param anchor)
    ext k
    fin_cases k <;> simp [w,axial]
  rw [he]
  exact (param_smooth _).comp ((contDiff_const.add axial.contDiff).contMDiff)

def ramp (b q : ℝ) := Real.smoothTransition ((q-b)/(1-b))
def freeWeight (b q : ℝ) := cutoff ((q-b)/(1-b))

theorem ramp_smooth (b : ℝ) : ContDiff ℝ ∞ (ramp b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem weight_smooth (b : ℝ) : ContDiff ℝ ∞ (freeWeight b) :=
  cutoff_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem weight_pos {b q : ℝ} (h : q ∈ Ioo b 1) : 0 < freeWeight b q :=
  cutoff_pos ⟨div_pos (sub_pos.mpr h.1) (sub_pos.mpr (h.1.trans h.2)),
    (div_lt_one (sub_pos.mpr (h.1.trans h.2))).mpr (by linarith [h.2])⟩

def adjust (m : Sites) (b t : ℝ) (B : Param) (z : Arc) : Y :=
  ramp b z.2 • B.1 (feature (m z.1 t).val) +
  freeWeight b z.2 • (B.2.1 (feature (arcPoint z).val) + z.2 • B.2.2.1 + B.2.2.2)

def curve (A : Curves) (m : Sites) (b : ℝ) (B : Param) (i : J) (t q : ℝ) : Y :=
  A i t q + cutoff t • adjust m b t B (i,q)

def val (A : Curves) (t : ℝ) (z : Arc) : Y := A z.1 t z.2

structure SmoothData (F : Movie) (A : Curves) (m : Sites) : Prop where
  background : Smooth F
  arcs : ∀ i, ContDiff ℝ ∞ (uncurry (A i))
  feet : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (m i)
  matchFoot : ∀ i t, A i t 1 = F t (m i t)

variable {F : Movie} {A : Curves} {m : Sites} {b t q : ℝ}

theorem starts_fixed (hb : b < 1) (hq : q ≤ b) (A : Curves) (m : Sites)
    (B : Param) (i : J) (t : ℝ) : curve A m b B i t q = A i t q := by
  have he : (q-b)/(1-b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr hb.le)
  simp [curve,adjust,ramp,freeWeight,Real.smoothTransition.zero_of_nonpos he,
    cutoff_off (t:=(q-b)/(1-b)) (fun h => he.not_gt h.1)]

theorem ends_match (h : SmoothData F A m) (hb : b < 1) (B : Param) (i : J) (t : ℝ) :
    curve A m b B i t 1 = vary F B.1 t (m i t) := by
  simp [curve,adjust,ramp,freeWeight,div_self (sub_pos.mpr hb).ne',cutoff,
    Real.smoothTransition.one,Real.smoothTransition.zero,h.matchFoot,vary]

theorem times_fixed (ht : t ∉ Ioo (0:ℝ) 1) (A : Curves) (m : Sites)
    (b : ℝ) (B : Param) (i : J) : curve A m b B i t = A i t := by
  funext q
  simp [curve,cutoff_off ht]

theorem curve_zero (A : Curves) (m : Sites) (b : ℝ) : curve A m b 0 = A := by
  funext i t q
  simp [curve,adjust]

theorem smooth_curve (h : SmoothData F A m) (b : ℝ) (i : J) :
    ContDiff ℝ ∞ (fun z : Param × ℝ × ℝ => curve A m b z.1 i z.2.1 z.2.2) := by
  have hm : ContDiff ℝ ∞ (fun t => feature (m i t).val) :=
    (feature_sphere.comp (h.feet i)).contDiff
  have ha : ContDiff ℝ ∞ (fun q => feature (arcPoint (i,q)).val) :=
    (feature_sphere.comp (arcPoint_curve i)).contDiff
  have hx := h.arcs i
  unfold curve adjust
  refine (hx.comp contDiff_snd).add ((cutoff_smooth.comp contDiff_snd.fst).smul ?_)
  refine ((ramp_smooth b |>.comp contDiff_snd.snd).smul
    (contDiff_fst.fst.clm_apply (hm.comp contDiff_snd.fst))).add ?_
  exact ((weight_smooth b).comp contDiff_snd.snd).smul
    (((contDiff_fst.snd.fst.clm_apply (ha.comp contDiff_snd.snd)).add
      (contDiff_snd.snd.smul contDiff_fst.snd.snd.fst)).add contDiff_fst.snd.snd.snd)

theorem vary_good {u : U} (h : Allowed u F) (hu : IsOpen u) :
    ∀ᶠ B : Param in 𝓝 0, Allowed u (vary F B.1) := by
  have hnear : ∀ᶠ B in 𝓝 (0:Coeff), ∀ t ∈ Icc (0:ℝ) 1, Good u (vary F B t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    apply (vary_first h.smooth).good (t:=(0,t)) hu
    change Good u (vary F 0 t)
    rw [vary_zero]
    exact h.good _
  filter_upwards [(continuous_fst.continuousAt (x:=(0:Param))).eventually hnear] with B hB
  refine ⟨vary_smooth h.smooth _,fun t => ?_⟩
  rcases em (t ∈ Ioo (0:ℝ) 1) with ht | ht
  · exact hB t (Ioo_subset_Icc_self ht)
  rw [vary_off F _ ht]; exact h.good _

theorem smooth_slice (h : SmoothData F A m) (b : ℝ) (i : J) (B : Param) :
    ContDiff ℝ ∞ (uncurry (curve A m b B i)) :=
  (smooth_curve h b i).comp (f:=fun x => (B,x)) (contDiff_const.prodMk contDiff_id)

theorem smooth_background_site (h : SmoothData F A m) (i : J) :
    ContDiff ℝ ∞ (fun z : Param × ℝ => vary F z.1.1 z.2 (m i z.2)) := by
  have hs : ContDiff ℝ ∞ (fun s => F s (m i s)) :=
    (h.background.comp (contMDiff_id.prodMk (h.feet i))).contDiff
  have hm : ContDiff ℝ ∞ (fun s => feature (m i s).val) :=
    (feature_sphere.comp (h.feet i)).contDiff
  exact (hs.comp contDiff_snd).add ((cutoff_smooth.comp contDiff_snd).smul
    (contDiff_fst.fst.clm_apply (hm.comp contDiff_snd)))

end SphereQ.Route
end
#print axioms SphereQ.Route.smooth_curve
#print axioms SphereQ.Route.vary_good
