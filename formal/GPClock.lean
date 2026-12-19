import GPFinite

/-!
# Choosing a new time coordinate on the trace

The time tilt is s = t + cutoff(t) ℓ(y). For ℓ sufficiently small this
is increasing both on each material trajectory and on every vertical
line through the compact region of interest. The second condition
ensures that intersections of different sheets still occur at a
common original time. Outside the comparison interval time is unchanged.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.GP

abbrev Tilt := Y →L[ℝ] ℝ

def weighted (w : World) : Y := cutoff w.1 • w.2
def clock (b : Tilt) (w : World) : ℝ := w.1 + b (weighted w)
def warp (b : Tilt) (w : World) : World := (clock b w,w.2)
def track (F : Movie) (b : Tilt) (x : S) (t : ℝ) := clock b (t,F t x)
def vertical (b : Tilt) (y : Y) (t : ℝ) := clock b (t,y)
def swept (F : Movie) : Set Y := uncurry F '' (Icc (0 : ℝ) 1 ×ˢ univ)

structure Safe (F : Movie) (b : Tilt) : Prop where
  source : ∀ x t, 0 < deriv (track F b x) t
  target : ∀ y ∈ swept F, ∀ t, 0 < deriv (vertical b y) t

variable {F : Movie} {b : Tilt} {t : ℝ}

theorem weighted_smooth : ContDiff ℝ ∞ weighted :=
  (cutoff_smooth.comp contDiff_fst).smul contDiff_snd

theorem clock_smooth (b : Tilt) : ContDiff ℝ ∞ (clock b) :=
  contDiff_fst.add (b.contDiff.comp weighted_smooth)

theorem warp_smooth (b : Tilt) : ContDiff ℝ ∞ (warp b) :=
  (clock_smooth b).prodMk contDiff_snd

theorem clock_off (b : Tilt) (y : Y) (ht : t ∉ Ioo (0 : ℝ) 1) : clock b (t,y) = t := by
  simp [clock,weighted,cutoff_off ht]

theorem clock_time_deriv (b : Tilt) {g : ℝ → Y} (hg : DifferentiableAt ℝ g t) :
    deriv (fun s => s + b (g s)) t = 1 + b (deriv g t) :=
  ((hasDerivAt_id' t).add (b.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt)).deriv

theorem deriv_in_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → Y} (hg : ContDiff ℝ ∞ g) :
    Continuous (fun z : ℝ × E => deriv (fun t => g (t,z.2)) z.1) := by
  have hd (z : ℝ × E) : deriv (fun t => g (t,z.2)) z.1 = fderiv ℝ g z (1,0) := by
    have hj : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((hg.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hj).deriv
  simp_rw [hd]
  exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const

def material (F : Movie) (t : ℝ) (x : S) := cutoff t • F t x

theorem material_smooth (h : Smooth F) : Smooth (material F) :=
  (cutoff_smooth.contMDiff.comp contMDiff_fst).smul h

theorem trajectory_smooth (h : Smooth F) (x : S) :
    ContDiff ℝ ∞ (fun t => F t x) := by
  have hc := (spatial_smooth h x).comp
    (show ContDiff ℝ ∞ (fun t : ℝ => (t,(0 : P))) from contDiff_id.prodMk contDiff_const)
  simpa only [comp_def,at_center] using hc

theorem velocity_cont (h : Smooth F) :
    Continuous (fun z : ℝ × S => deriv (fun t => F t z.2) z.1) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  let k := chartAt P x
  have hx : x ∈ k.source := mem_chart_source _ _
  have hc : ContinuousAt (fun z : ℝ × S => (z.1,k z.2)) (t,x) :=
    continuousAt_fst.prodMk ((k.continuousAt hx).comp (f := Prod.snd) continuousAt_snd)
  have hv := (deriv_in_time (spatial_smooth h x)).continuousAt.comp hc
  apply hv.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually
    (k.open_source.eventually_mem hx)] with z hz
  change _ = deriv (fun s => F s (k.symm (k z.2))) z.1
  rw [k.left_inv hz]

theorem track_cont_deriv (h : Smooth F) :
    Continuous (fun z : Tilt × (ℝ × S) => deriv (track F z.1 z.2.2) z.2.1) := by
  have hd (b : Tilt) (x : S) (t : ℝ) :
      deriv (track F b x) t = 1 + b (deriv (fun s => material F s x) t) :=
    clock_time_deriv b ((trajectory_smooth (material_smooth h) x).differentiable (by simp) t)
  simp_rw [hd]
  exact continuous_const.add (continuous_fst.clm_apply
    ((velocity_cont (material_smooth h)).comp continuous_snd))

theorem vertical_cont_deriv :
    Continuous (fun z : Tilt × (ℝ × Y) => deriv (vertical z.1 z.2.2) z.2.1) := by
  have hd (b : Tilt) (y : Y) (t : ℝ) :
      deriv (vertical b y) t = 1 + b (deriv (fun s => weighted (s,y)) t) := by
    have hc : ContDiff ℝ ∞ (fun s => weighted (s,y)) :=
      weighted_smooth.comp (f := fun s => (s,y)) (contDiff_id.prodMk contDiff_const)
    exact clock_time_deriv b (hc.differentiable (by simp) t)
  simp_rw [hd]
  exact continuous_const.add (continuous_fst.clm_apply
    ((deriv_in_time weighted_smooth).comp continuous_snd))

theorem external_deriv {g : ℝ → ℝ} (hg : ∀ s ∉ Ioo (0 : ℝ) 1, g s = s)
    (ht : t ∉ Icc (0 : ℝ) 1) : 0 < deriv g t := by
  have he : g =ᶠ[𝓝 t] id := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem ht] with s hs
    exact hg s fun hm => hs (Ioo_subset_Icc_self hm)
  rw [he.deriv_eq,deriv_id]
  exact one_pos

theorem safe_near (h : Smooth F) : ∀ᶠ b in 𝓝 (0 : Tilt), Safe F b := by
  have h₁ : ∀ᶠ b in 𝓝 (0 : Tilt), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set S),
      0 < deriv (track F b z.2) z.1 := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro z _
    have he : track F 0 z.2 = id := by funext s; simp [track,clock]
    exact ((track_cont_deriv h).tendsto (0,z)).eventually
      (lt_mem_nhds (by change 0 < deriv (track F 0 z.2) z.1; rw [he,deriv_id]; exact one_pos))
  have hc : IsCompact (swept F) := (isCompact_Icc.prod isCompact_univ).image h.cont
  have h₂ : ∀ᶠ b in 𝓝 (0 : Tilt), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ swept F,
      0 < deriv (vertical b z.2) z.1 := by
    apply (isCompact_Icc.prod hc).eventually_forall_of_forall_eventually
    intro z _
    have he : vertical 0 z.2 = id := by funext s; simp [vertical,clock]
    exact (vertical_cont_deriv.tendsto (0,z)).eventually
      (lt_mem_nhds (by change 0 < deriv (vertical 0 z.2) z.1; rw [he,deriv_id]; exact one_pos))
  filter_upwards [h₁,h₂] with b hb hc'
  constructor
  · intro x t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact hb (t,x) ⟨ht,mem_univ _⟩
    · exact external_deriv (fun _ hs => clock_off _ _ hs) ht
  · intro y hy t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact hc' (t,y) ⟨ht,hy⟩
    · exact external_deriv (fun _ hs => clock_off _ _ hs) ht

theorem swept_mem (F : Movie) (ht : t ∈ Icc (0 : ℝ) 1) (x : S) :
    F t x ∈ swept F := ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩

theorem Safe.track_mono (h : Safe F b) (x : S) : StrictMono (track F b x) :=
  strictMono_of_deriv_pos (h.source x)

theorem Safe.vertical_mono (h : Safe F b) (y : Y) (hy : y ∈ swept F) :
    StrictMono (vertical b y) :=
  strictMono_of_deriv_pos (h.target y hy)

theorem Safe.track_bijective (h : Safe F b) (hs : Smooth F) (x : S) :
    Bijective (track F b x) := by
  refine ⟨(h.track_mono x).injective,?_⟩
  have hc : Continuous (track F b x) :=
    (clock_smooth b).continuous.comp (continuous_id.prodMk (trajectory_smooth hs x).continuous)
  intro s
  by_cases hm : s ∈ Icc (0 : ℝ) 1
  · have h₀ : track F b x 0 = 0 := clock_off _ _ (by simp)
    have h₁ : track F b x 1 = 1 := clock_off _ _ (by simp)
    have he := intermediate_value_Icc zero_le_one hc.continuousOn
    rw [h₀,h₁] at he
    obtain ⟨t,_,ht⟩ := he hm
    exact ⟨t,ht⟩
  · exact ⟨s,clock_off _ _ (fun h' => hm (Ioo_subset_Icc_self h'))⟩

end SphereQ.GP
end
#print axioms SphereQ.GP.safe_near
