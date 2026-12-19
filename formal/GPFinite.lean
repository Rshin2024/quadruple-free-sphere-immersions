import GPTrace

/-!
# Finiteness before separating event times

The ordered zero set is locally discrete by the inverse function
theorem. Uniform injectivity of the moving immersion in a source patch
excludes convergence to a partial diagonal. Thus this zero set is
compact even if several distinct event values share one time.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.GP

structure Stage (F : Movie) : Prop where
  regular : Regular F
  start : Free (F 0)
  finish : Free (F 1)
  four : RegularSystems F 4
  five : RegularSystems F 5

abbrev Tuple := ℝ × (Fin 4 → S)

def valAt (F : Movie) (i : Fin 4) (z : Tuple) := F z.1 (z.2 i)
def hit (F : Movie) (z : Tuple) : World := (z.1,valAt F 0 z)

def roots (F : Movie) : Set Tuple :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ Coincidence (F z.1) z.2 (valAt F 0 z)}

def events (F : Movie) : Set World :=
  {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ ∃ p, Coincidence (F w.1) p w.2}

variable {F : Movie} {t : ℝ} {y : Y} {p : Fin 4 → S}

theorem val_cont (h : Smooth F) (i : Fin 4) : Continuous (valAt F i) :=
  h.cont.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem Stage.interior_time (h : Stage F) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : Coincidence (F t) p y) : t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
  · rintro rfl
    exact h.start _ _ hp
  · rintro rfl
    exact h.finish _ _ hp

theorem roots_closed (h : Regular F) : IsClosed (roots F) := by
  apply isClosed_iff_frequently.mpr
  intro z hz
  have ht : z.1 ∈ Icc (0 : ℝ) 1 := by
    apply isClosed_iff_frequently.mp (isClosed_Icc.preimage (continuous_fst (Y := Fin 4 → S))) z
    exact hz.mono fun _ hw => hw.1
  have hv (i : Fin 4) : valAt F i z = valAt F 0 z := by
    apply isClosed_iff_frequently.mp (isClosed_eq (val_cont h.1 i) (val_cont h.1 0)) z
    exact hz.mono fun _ hw => hw.2.2 i
  refine ⟨ht,?_,hv⟩
  intro i j he
  obtain ⟨V,hV,hI⟩ := (firstOrder_of_continuous (slices_continuous h.1)).patch
    (t := z.1) (h.2 z.1) (z.2 i)
  have hV' : V ∈ 𝓝 (z.2 j) := he ▸ hV
  have h₁ : ∀ᶠ w in 𝓝 z, w.2 i ∈ V :=
    (((continuous_apply i).comp continuous_snd).tendsto z).eventually (eventually_mem_set.mpr hV)
  have h₂ : ∀ᶠ w in 𝓝 z, w.2 j ∈ V :=
    (((continuous_apply j).comp continuous_snd).tendsto z).eventually (eventually_mem_set.mpr hV')
  have h₃ : ∀ᶠ w in 𝓝 z, InjOn (F w.1) V := (continuous_fst.tendsto z).eventually hI
  obtain ⟨w,hw,hi,hj,hin⟩ := (hz.and_eventually (h₁.and (h₂.and h₃))).exists
  exact hw.2.1 (hin hi hj ((hw.2.2 i).trans (hw.2.2 j).symm))

def encode (F : Movie) (c : Fin 4 → S) (z : Tuple) : Data 4 :=
  (z.1,coords c z.2,valAt F 0 z)

theorem encode_cont (h : Smooth F) {z : Tuple} {c : Fin 4 → S}
    (hc : ∀ i, z.2 i ∈ (chartAt P (c i)).source) :
    ContinuousAt (encode F c) z := by
  have hh : ContinuousAt (fun w : Tuple => coords c w.2) z := by
    apply continuousAt_pi.mpr
    intro i
    exact ((chartAt P (c i)).continuousAt (hc i)).comp
      (f := fun w : Tuple => w.2 i) ((continuous_apply i).comp continuous_snd).continuousAt
  exact continuousAt_fst.prodMk (hh.prodMk (val_cont h 0).continuousAt)

theorem Stage.root_isolated (h : Stage F) {z : Tuple} (hz : z ∈ roots F) :
    ∀ᶠ w in 𝓝 z, w ∈ roots F → w = z := by
  obtain ⟨c,hc,h₀,hD⟩ := four_at h.four (h.interior_time hz.1 hz.2) hz.2
  let u := encode F c z
  have hs : ContDiffAt ℝ ∞ (system F c) u := (system_smooth h.regular.1 c).contDiffAt
  obtain ⟨A,ha⟩ := derivative_equiv hs hD four_dim
  let e := hs.toOpenPartialHomeomorph _ ha (by simp)
  have he : u ∈ e.source := hs.mem_toOpenPartialHomeomorph_source ha (by simp)
  have hmem : ∀ᶠ w in 𝓝 z, ∀ i, w.2 i ∈ (chartAt P (c i)).source := by
    apply eventually_all.mpr
    intro i
    exact (((continuous_apply i).comp continuous_snd).tendsto z).eventually
      ((chartAt P (c i)).open_source.eventually_mem (hc i))
  filter_upwards [hmem,(encode_cont h.regular.1 hc).eventually_mem (e.open_source.mem_nhds he)]
    with w hw hwe
  intro hr
  have hv : system F c (encode F c w) = 0 := by
    funext i
    change F w.1 ((chartAt P (c i)).symm (chartAt P (c i) (w.2 i))) - valAt F 0 w = 0
    rw [(chartAt P (c i)).left_inv (hw i),hr.2.2 i,sub_self]
  have heq : encode F c w = encode F c z := e.injOn hwe he (hv.trans h₀.symm)
  have ht : w.1 = z.1 := congrArg (fun a : Data 4 => a.1) heq
  refine Prod.ext ht ?_
  funext i
  exact (chartAt P (c i)).injOn (hw i) (hc i)
    (congrArg (fun a : Data 4 => a.2.1 i) heq)

theorem Stage.roots_finite (h : Stage F) : (roots F).Finite := by
  have hc : IsCompact (roots F) :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (roots_closed h.regular)
      (fun z hz => ⟨hz.1,mem_univ z.2⟩)
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨V,hV,ho,hz'⟩ := _root_.mem_nhds_iff.mp (h.root_isolated hz)
  refine ⟨V,ho,Set.ext fun w => ?_⟩
  constructor
  · rintro ⟨hw,hr⟩
    exact hV hw hr
  · rintro rfl
    exact ⟨hz',hz⟩

theorem Stage.events_finite (h : Stage F) : (events F).Finite := by
  apply (h.roots_finite.image (hit F)).subset
  rintro ⟨t,y⟩ ⟨ht,p,hp⟩
  have hv : valAt F 0 (t,p) = y := hp.2 0
  exact ⟨(t,p),⟨ht,by rw [hv]; exact hp⟩,Prod.ext rfl hv⟩

theorem Stage.full (h : Stage F) (ht : t ∈ Icc (0 : ℝ) 1) (hp : Coincidence (F t) p y) :
    ∀ x, F t x = y → ∃ i, x = p i :=
  full_fibre h.five (h.interior_time ht hp) hp

theorem Stage.independent (h : Stage F) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : Coincidence (F t) p y) : ∃ A, Independent F t p A :=
  independent_normals h.regular h.four (h.interior_time ht hp) hp

theorem first_stage {u : U} (h : Regular F) (hu : IsOpen u)
    (hf : ∀ t x, F t x ∈ u) (h0 : Free (F 0)) (h1 : Free (F 1)) :
    ∃ G : Movie, Stage G ∧ (∀ t x, G t x ∈ u) ∧ ∀ t ∉ Ioo (0 : ℝ) 1, G t = F t := by
  obtain ⟨B,_,hr,hin,h4,h5⟩ := polynomial_step h hu hf univ univ_mem
  have he : ∀ t ∉ Ioo (0 : ℝ) 1, vary F B t = F t := fun _ => vary_off F B
  exact ⟨vary F B,⟨hr,by rw [he 0 (by simp)]; exact h0,
    by rw [he 1 (by simp)]; exact h1,h4,h5⟩,hin,he⟩

end SphereQ.GP
end
#print axioms SphereQ.GP.Stage.events_finite
#print axioms SphereQ.GP.first_stage
