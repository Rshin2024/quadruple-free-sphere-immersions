import GPIncidence

/-!
# From incidence derivatives to spacetime conormals

At a regular zero the common tangent of the four trace sheets is zero:
such a tangent, with its four source lifts, would be in the kernel of
the incidence derivative. We transfer this assertion to the centred
stereographic parametrizations and take the four quotient functionals.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing
open scoped ContDiff Manifold Topology
namespace SphereQ.GP

variable {k : ℕ} {F : Movie} {x c : S} {t : ℝ} {y : Y}

def coords (c p : Fin k → S) := fun i => chartAt P (c i) (p i)

theorem system_at {p : Fin k → S} (hs : RegularSystems F k)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hp : Injective p) (he : ∀ i, F t (p i) = y) :
    ∃ c : Fin k → S, (∀ i, p i ∈ (chartAt P (c i)).source) ∧
      system F c (t,coords c p,y) = 0 ∧
      Surjective (fderiv ℝ (system F c) (t,coords c p,y)) := by
  choose b hb using fun i => atlas (p i)
  let c := origin ∘ b
  let z : Data k := (t,coords c p,y)
  have hpts : points c z = p := funext fun i => (chartAt P (c i)).left_inv (hb i)
  have hz : system F c z = 0 := by
    funext i
    change F t (points c z i) - y = 0
    rw [hpts,he,sub_self]
  refine ⟨c,hb,hz,hs b z ht ?_ hz⟩
  rw [show origin ∘ b = c from rfl,hpts]
  exact hp

theorem four_dim : Module.finrank ℝ (Data 4) = Module.finrank ℝ (Equations 4) := by
  rw [data_dim,equations_dim]

theorem four_at {p : Fin 4 → S} (hs : RegularSystems F 4)
    (ht : t ∈ Ioo (0 : ℝ) 1) (he : Coincidence (F t) p y) :
    ∃ c : Fin 4 → S, (∀ i, p i ∈ (chartAt P (c i)).source) ∧
      system F c (t,coords c p,y) = 0 ∧
      Injective (fderiv ℝ (system F c) (t,coords c p,y)) := by
  obtain ⟨c,hc,hz,hD⟩ := system_at hs ht he.1 he.2
  exact ⟨c,hc,hz,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank four_dim
    (f := (fderiv ℝ (system F c) (t,coords c p,y)).toLinearMap)).mpr hD⟩

theorem no_five (hs : RegularSystems F 5) (ht : t ∈ Ioo (0 : ℝ) 1)
    (p : Fin 5 → S) (hp : Injective p) (he : ∀ i, F t (p i) = y) : False := by
  obtain ⟨c,_,_,hD⟩ := system_at hs ht hp he
  have h := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (system F c) (t,coords c p,y)).toLinearMap) hD
  rw [data_dim,equations_dim] at h
  omega

theorem full_fibre (hs : RegularSystems F 5) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p : Fin 4 → S} (he : Coincidence (F t) p y) (x : S) (hx : F t x = y) :
    ∃ i, x = p i := by
  by_contra! hn
  let q : Fin 5 → S := Fin.cons x p
  have hi : Injective q := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intro _
      rfl
    · simp [q,hn]
    · intro h
      exact (hn a (by simpa [q] using h.symm)).elim
    · intro h
      have hab : p a = p b := by simpa [q] using h
      rw [he.1 hab]
  refine no_five hs ht q hi (y := y) ?_
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · exact hx
  · simpa only [q,Fin.cons_succ] using he.2 a

/-- Trace in a fixed source chart with physical time as first coordinate. -/
def traceIn (F : Movie) (c : S) (z : Patch) : World := (z.1,F z.1 (param c z.2))

def tangent (F : Movie) (t : ℝ) (x : S) := fderiv ℝ (traceIn F x) (t,0)

theorem trace_smooth (hs : Smooth F) (c : S) : ContDiff ℝ ∞ (traceIn F c) :=
  contDiff_fst.prodMk (spatial_smooth hs c)

theorem trace_time (hs : Smooth F) (c : S) (z v : Patch) :
    (fderiv ℝ (traceIn F c) z v).1 = v.1 := by
  have h := ((trace_smooth hs c).differentiable (by simp) z).hasFDerivAt.fst
  exact DFunLike.congr_fun (h.unique hasFDerivAt_fst) v

theorem based_tangent (F : Movie) (t : ℝ) (x : S) (y : Y) :
    fderiv ℝ (traceMap (onPatch (based F t y) (param x))) 0 = tangent F t x := by
  have he : traceMap (onPatch (based F t y) (param x)) =
      (fun z : Patch => traceIn F x ((t,0) + z) - (t,y)) := by
    funext z
    simp [traceMap,onPatch,based,traceIn]
  rw [he,fderiv_sub_const,fderiv_comp_add_left,add_zero]
  rfl

theorem tangent_injective (h : Regular F) (t : ℝ) (x : S) :
    Injective (tangent F t x) := by
  let y := F t x
  have hb := h.based t y
  have hsheet : Sheet (onPatch (based F t y) (param x)) := by
    refine ⟨?_,Eventually.of_forall fun _ => (spatial_smooth hb.1 x).contDiffAt,?_⟩
    · change F (t+0) (param x 0) - y = 0
      rw [add_zero,at_center]
      exact sub_self _
    · have hi : Injective (fderiv ℝ (based F t y 0 ∘ param x) (ctr x)) := (hb.chart 0 x).2
      rw [center_zero] at hi
      exact hi
  rw [← based_tangent F t x y]
  exact hsheet.trace_rank

theorem trace_change (hs : Smooth F) (hc : x ∈ (chartAt P c).source)
    (t : ℝ) (v : Patch) :
    ∃ a : Patch, fderiv ℝ (traceIn F c) (t,chartAt P c x) a = tangent F t x v := by
  let r := chartAt P c ∘ param x
  have hch : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt P c) (chartAt P c).source :=
    contMDiffOn_chart
  have hc' : (chartAt P c).source ∈ 𝓝 (param x 0) := by
    rw [at_center]
    exact (chartAt P c).open_source.mem_nhds hc
  have hr : ContDiffAt ℝ ∞ r 0 :=
    ((hch.contMDiffAt hc').comp 0 (param_smooth x 0)).contDiffAt
  let g := fun z : Patch => (z.1,r z.2)
  have hg : ContDiffAt ℝ ∞ g (t,0) := contDiffAt_fst.prodMk (hr.comp (t,(0 : P)) (f := Prod.snd) contDiffAt_snd)
  have ht : Tendsto (fun z : Patch => param x z.2) (𝓝 (t,0)) (𝓝 (param x 0)) :=
    ((param_smooth x).continuous.comp continuous_snd).tendsto _
  have he : traceIn F c ∘ g =ᶠ[𝓝 (t,0)] traceIn F x := by
    filter_upwards [ht.eventually (eventually_mem_set.mpr hc')] with z hz
    change (z.1,F z.1 ((chartAt P c).symm (chartAt P c (param x z.2)))) = _
    rw [(chartAt P c).left_inv hz]
    rfl
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hg₀ : g (t,0) = (t,chartAt P c x) := by simp [g,r]
  rw [fderiv_comp _ ((trace_smooth hs c).differentiable (by simp) _)
    (hg.differentiableAt (by simp)),hg₀] at hd
  exact ⟨fderiv ℝ g (t,0) v,DFunLike.congr_fun hd v⟩

theorem system_derivative (hs : Smooth F) (c : Fin k → S) (z v : Data k)
    (i : Fin k) :
    fderiv ℝ (system F c) z v i =
      (fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i) (v.1,v.2.1 i)).2 - v.2.2 := by
  let R := fun w : Data k => (w.1,w.2.1 i)
  have hr := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    ((hasFDerivAt_apply i (z.2.1)).comp z hasFDerivAt_snd.fst)
  have h₁ := (((trace_smooth hs (c i)).differentiable (by simp) (R z)).hasFDerivAt.comp z hr).snd
  have h₂ := h₁.sub (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have h₃ := (hasFDerivAt_apply i (system F c z)).comp z
    ((system_smooth hs c).differentiable (by simp) z).hasFDerivAt
  exact DFunLike.congr_fun (h₃.unique h₂) v

theorem common_tangent (hs : Smooth F) (h4 : RegularSystems F 4)
    (ht : t ∈ Ioo (0 : ℝ) 1) {p : Fin 4 → S} (he : Coincidence (F t) p y)
    {w : World} (hw : ∀ i, ∃ v, tangent F t (p i) v = w) : w = 0 := by
  obtain ⟨c,hc,_,hi⟩ := four_at h4 ht he
  choose v hv using hw
  choose a ha using fun i => trace_change hs (hc i) t (v i)
  let z := (t,coords c p,y)
  let b : Data 4 := (w.1,fun i => (a i).2,w.2)
  have hz : fderiv ℝ (system F c) z b = 0 := by
    funext i
    have h := (ha i).trans (hv i)
    have htime : (a i).1 = w.1 := (trace_time hs _ _ _).symm.trans (congrArg Prod.fst h)
    rw [system_derivative hs]
    change (fderiv ℝ (traceIn F (c i)) (t,chartAt P (c i) (p i)) (w.1,(a i).2)).2 -
      w.2 = 0
    rw [← htime,Prod.mk.eta,h,sub_self]
  have hb : b = 0 := hi (hz.trans (map_zero _).symm)
  have h₁ : w.1 = 0 := congrArg Prod.fst hb
  have h₂ : w.2 = 0 := congrArg (fun d : Data 4 => d.2.2) hb
  exact Prod.ext h₁ h₂

/-- The trace has codimension one. Quotienting by its range gives
a real functional with precisely that kernel. -/
theorem conormal (L : Patch →L[ℝ] World) (hi : Injective L) :
    ∃ N : World →L[ℝ] ℝ, ∀ w, N w = 0 ↔ ∃ v, L v = w := by
  let R := L.toLinearMap.range
  have hdim : Module.finrank ℝ (World ⧸ R) = Module.finrank ℝ ℝ := by
    have h := R.finrank_quotient_add_finrank
    have hr : Module.finrank ℝ R = Module.finrank ℝ Patch :=
      LinearMap.finrank_range_of_inj (f := L.toLinearMap) hi
    rw [hr] at h
    have hW : Module.finrank ℝ World = 4 := by
      rw [rank_world]
      simp [Levels]
    have hP : Module.finrank ℝ Patch = 3 := by
      simp [Patch,MarkedDisks.Plane,Module.finrank_prod]
    rw [hW,hP] at h
    rw [Module.finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq (World ⧸ R) ℝ hdim
  refine ⟨(e.toLinearMap.comp R.mkQ).toContinuousLinearMap,?_⟩
  intro w
  change e (Submodule.Quotient.mk w) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective,Submodule.Quotient.mk_eq_zero]
  rfl

def Independent (F : Movie) (t : ℝ) (p : Fin 4 → S) (A : World →L[ℝ] Levels) : Prop :=
  Injective A ∧ ∀ i v, A (tangent F t (p i) v) i = 0

theorem independent_normals (hr : Regular F) (h4 : RegularSystems F 4)
    (ht : t ∈ Ioo (0 : ℝ) 1) {p : Fin 4 → S} (he : Coincidence (F t) p y) :
    ∃ A, Independent F t p A := by
  choose N hN using fun i => conormal (tangent F t (p i)) (tangent_injective hr t (p i))
  let A := ContinuousLinearMap.pi N
  refine ⟨A,?_,fun i v => (hN i _).mpr ⟨v,rfl⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  exact common_tangent hr.1 h4 ht he fun i => (hN i w).mp (congrFun hw i)

end SphereQ.GP
end
#print axioms SphereQ.GP.independent_normals
