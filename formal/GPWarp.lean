import GPClock

/-!
# Reparametrizing a tilted trace by the new time

In every source chart the parameter change is triangular and has a
positive time derivative. Its inverse is jointly smooth. Differentiating
the commuting diagram of the old and new traces proves both the
immersion condition and the conormal transformation rule.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.GP

theorem triangular_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} {z : ℝ × E} (hg : DifferentiableAt ℝ g z)
    (hd : 0 < deriv (fun t => g (t,z.2)) z.1) :
    Injective (fderiv ℝ (fun v => (g v,v.2)) z) := by
  have htime : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hn : fderiv ℝ g z (1,0) ≠ 0 :=
    ((hg.hasFDerivAt.comp_hasDerivAt z.1 htime).deriv.symm.trans_ne hd.ne')
  rw [(hg.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨t,x⟩ hv
  change (fderiv ℝ g z (t,x),x) = (0,0) at hv
  obtain ⟨ht,rfl⟩ := Prod.mk.inj hv
  have he : t • ((1 : ℝ),(0 : E)) = (t,0) := by simp
  rw [← he,map_smul] at ht
  rw [(smul_eq_zero.mp ht).resolve_right hn]
  rfl

theorem smooth_inversion {f g : Patch → Patch} (hs : ContDiff ℝ ∞ f)
    (hi : ∀ z, Injective (fderiv ℝ f z)) (hl : LeftInverse g f) (hr : RightInverse g f) :
    ContDiff ℝ ∞ g := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := hr.surjective y
  have hh : ContDiffAt ℝ ∞ f x := hs.contDiffAt
  obtain ⟨A,ha⟩ := derivative_equiv hh (hi x) rfl
  apply (hh.to_localInverse ha (by simp)).congr_of_eventuallyEq
  filter_upwards [(hh.hasStrictFDerivAt' ha (by simp)).eventually_right_inverse] with z hz
  exact hl.injective ((hr z).trans hz.symm)

def oldTime (F : Movie) (b : Tilt) (x : S) := invFun (track F b x)
def tilted (F : Movie) (b : Tilt) : Movie := fun s x => F (oldTime F b x s) x

def advance (F : Movie) (b : Tilt) (c : S) (z : Patch) : Patch :=
  (track F b (param c z.2) z.1,z.2)

def retreat (F : Movie) (b : Tilt) (c : S) (z : Patch) : Patch :=
  (oldTime F b (param c z.2) z.1,z.2)

variable {F : Movie} {b : Tilt} {t : ℝ}

theorem Safe.left (h : Safe F b) (x : S) (t : ℝ) :
    oldTime F b x (track F b x t) = t :=
  leftInverse_invFun (h.track_mono x).injective t

theorem Safe.right (h : Safe F b) (hs : Smooth F) (x : S) (s : ℝ) :
    track F b x (oldTime F b x s) = s :=
  rightInverse_invFun (h.track_bijective hs x).2 s

theorem Safe.tilted_off (h : Safe F b) (ht : t ∉ Ioo (0 : ℝ) 1) :
    tilted F b t = F t := by
  funext x
  have he : track F b x t = t := clock_off _ _ ht
  have ho := h.left x t
  rw [he] at ho
  rw [tilted,ho]

theorem Safe.old_mem (h : Safe F b) (hs : Smooth F) (x : S) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) : oldTime F b x s ∈ Icc (0 : ℝ) 1 := by
  by_contra ht
  have he : track F b x (oldTime F b x s) = oldTime F b x s :=
    clock_off _ _ (fun hu => ht (Ioo_subset_Icc_self hu))
  rw [h.right hs] at he
  exact ht (he ▸ hs')

theorem advance_smooth (h : Smooth F) (b : Tilt) (c : S) :
    ContDiff ℝ ∞ (advance F b c) :=
  ((clock_smooth b).comp (trace_smooth h c)).prodMk contDiff_snd

theorem Safe.advance_rank (h : Safe F b) (hs : Smooth F) (c : S) (z : Patch) :
    Injective (fderiv ℝ (advance F b c) z) :=
  triangular_rank (((clock_smooth b).comp (trace_smooth hs c)).differentiable (by simp) z)
    (h.source (param c z.2) z.1)

theorem Safe.retreat_smooth (h : Safe F b) (hs : Smooth F) (c : S) :
    ContDiff ℝ ∞ (retreat F b c) := by
  apply smooth_inversion (advance_smooth hs b c) (h.advance_rank hs c)
  · exact fun z => Prod.ext (h.left (param c z.2) z.1) rfl
  · exact fun z => Prod.ext (h.right hs (param c z.2) z.1) rfl

theorem Safe.tilted_smooth (h : Safe F b) (hs : Smooth F) : Smooth (tilted F b) := by
  rintro ⟨s,x⟩
  apply (smooth_at _ _ _).mpr
  exact ((spatial_smooth hs x).comp (h.retreat_smooth hs x)).contDiffAt

theorem Safe.warp_rank (h : Safe F b) (t : ℝ) (x : S) :
    Injective (fderiv ℝ (warp b) (t,F t x)) := by
  apply triangular_rank ((clock_smooth b).differentiable (by simp) _)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact h.target _ (swept_mem F ht x) t
  · exact external_deriv (fun _ hs => clock_off _ _ hs) ht

theorem Safe.commute (h : Safe F b) (c : S) :
    traceIn (tilted F b) c ∘ advance F b c = warp b ∘ traceIn F c := by
  funext z
  simp only [comp_apply,traceIn,advance,tilted,h.left]
  rfl

theorem Safe.trace_derivative (h : Safe F b) (hs : Smooth F) (t : ℝ) (x : S) (v : Patch) :
    tangent (tilted F b) (track F b x t) x (fderiv ℝ (advance F b x) (t,0) v) =
      fderiv ℝ (warp b) (t,F t x) (tangent F t x v) := by
  have he := congrArg (fun f : Patch → World => fderiv ℝ f (t,0)) (h.commute x)
  change fderiv ℝ (traceIn (tilted F b) x ∘ advance F b x) (t,0) =
    fderiv ℝ (warp b ∘ traceIn F x) (t,0) at he
  rw [fderiv_comp _ ((trace_smooth (h.tilted_smooth hs) x).differentiable (by simp) _)
      ((advance_smooth hs b x).differentiable (by simp) _),
    fderiv_comp _ ((warp_smooth b).differentiable (by simp) _)
      ((trace_smooth hs x).differentiable (by simp) _)] at he
  have h₁ : advance F b x (t,0) = (track F b x t,0) := by simp [advance]
  have h₂ : traceIn F x (t,0) = (t,F t x) := by simp [traceIn]
  rw [h₁,h₂] at he
  exact DFunLike.congr_fun he v

theorem Safe.advance_onto (h : Safe F b) (hs : Smooth F) (c : S) (z : Patch) :
    Surjective (fderiv ℝ (advance F b c) z) :=
  (LinearMap.injective_iff_surjective (f := (fderiv ℝ (advance F b c) z).toLinearMap)).mp
    (h.advance_rank hs c z)

theorem Safe.tangent_rank (h : Safe F b) (hr : Regular F) (s : ℝ) (x : S) :
    Injective (tangent (tilted F b) s x) := by
  obtain ⟨t,rfl⟩ := (h.track_bijective hr.1 x).2 s
  intro v u he
  obtain ⟨v',rfl⟩ := h.advance_onto hr.1 x (t,0) v
  obtain ⟨u',rfl⟩ := h.advance_onto hr.1 x (t,0) u
  rw [h.trace_derivative hr.1,h.trace_derivative hr.1] at he
  rw [tangent_injective hr t x (h.warp_rank t x he)]

theorem Safe.regular (h : Safe F b) (hr : Regular F) : Regular (tilted F b) := by
  have hs := h.tilted_smooth hr.1
  apply regular_of_charts
  intro s x
  refine ⟨(smooth_at _ _ _).mp (hs (s,x)),?_⟩
  change Injective (fderiv ℝ (tilted F b s ∘ param x) (ctr x))
  rw [center_zero]
  have hd := ((spatial_smooth hs x).differentiable (by simp) (s,0)).hasFDerivAt
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,(0 : P)))).prodMk hd
  have hx := hd.comp (0 : P) (f := fun p => (s,p))
    ((hasFDerivAt_const s (0 : P)).prodMk (hasFDerivAt_id _))
  intro v u he
  have hh : tangent (tilted F b) s x (0,v) = tangent (tilted F b) s x (0,u) := by
    unfold tangent traceIn
    rw [ht.fderiv]
    change fderiv ℝ (fun p => tilted F b s (param x p)) 0 v =
      fderiv ℝ (fun p => tilted F b s (param x p)) 0 u at he
    simp only [comp_def] at hx
    rw [hx.fderiv] at he
    exact Prod.ext rfl he
  exact (Prod.mk.inj (h.tangent_rank hr s x hh)).2

end SphereQ.GP
end
#print axioms SphereQ.GP.Safe.regular
