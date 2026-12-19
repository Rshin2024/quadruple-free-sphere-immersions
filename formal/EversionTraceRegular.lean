import EversionTraceJet
import EversionTraceConstraints

/-! # Simultaneous regularity of the double surface and its sections -/
noncomputable section
open Set Function Filter Module MeasureTheory
open scoped Topology ContDiff Manifold
namespace SphereQ.Trace
open Boundary

abbrev μ : Measure Coefficients := Measure.addHaar

variable {F : Movie} {a : E} {f : Raw} {b : Three}

theorem pair_ae (hf : Smooth F) :
    ∀ᵐ d ∂μ, ∀ a ∈ surface (extend F d),
      Surjective (fderiv ℝ (surfaceEq (extend F d)) a) := by
  have hs := controlled_ae (F:=system norms (increments F)) space_open
    (fun x hx d => system_smooth norms_smooth.contDiffAt (increments_smooth hf x hx d))
  filter_upwards [hs] with d hd
  intro x hx
  have hn : norms x = 0 := congrArg Prod.fst hx.2
  exact hd x hx.1 hx.2 (system_controlled norms_smooth.contDiffAt (increments_smooth hf x hx.1 d)
    (norms_onto hn) (value_control F hx.1 hn d) (jet_control F hx.1 hn d))

theorem curve_ae (hf : Smooth F) :
    ∀ᵐ d ∂μ, ∀ a ∈ curve (extend F d),
      Surjective (fderiv ℝ (curveEq (extend F d)) a) := by
  let p := projected (component 0)
  let L := system p (increments F)
  have hs (x : E) (hx : x ∈ space) (d : Coefficients) :
      ContDiffAt ℝ ∞ L (x,d) :=
    system_smooth (projected_smooth _).contDiffAt (increments_smooth hf x hx d)
  filter_upwards [controlled_ae space_open hs] with d hd
  intro x hx
  obtain ⟨⟨hr,hz⟩,hh⟩ := hx
  have hn : norms x = 0 := congrArg Prod.fst hz
  have hp : Surjective (fderiv ℝ p x) :=
    projected_onto (component_onto 0) hr.2.2.2 hn hh
  have h₀ : L (x,d) = 0 := Prod.ext (Prod.ext hn hh) (congrArg (fun z => z.2) hz)
  have hrank := hd x hr h₀ (system_controlled (projected_smooth _).contDiffAt
    (increments_smooth hf x hr d) hp (value_control F hr hn d) (jet_control F hr hn d))
  have hv := (((hs x hr d).comp x (f:=fun y => (y,d))
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have he := (hv.fst.fst.prodMk hv.snd).prodMk hv.fst.snd
  rw [show fderiv ℝ (curveEq (extend F d)) x = _ from he.fderiv]
  rintro ⟨⟨u,v⟩,w⟩
  obtain ⟨a,ha⟩ := hrank ((u,w),v)
  exact ⟨a,Prod.ext (Prod.ext (congrArg (fun z => z.1.1) ha) (congrArg (fun z => z.2) ha))
    (congrArg (fun z => z.1.2) ha)⟩

theorem reflected_ae (hf : Smooth F) :
    ∀ᵐ d ∂μ, ∀ a ∈ reflections (extend F d),
      Injective (fderiv ℝ (reflectionEq (extend F d)) a) := by
  let P := (component 0).prod (component 1)
  let L := system (projected P) (increments F)
  have hs (x : E) (hx : x ∈ space) (d : Coefficients) :
      ContDiffAt ℝ ∞ L (x,d) :=
    system_smooth (projected_smooth _).contDiffAt (increments_smooth hf x hx d)
  have hs' : ContDiffOn ℝ ∞ L (space ×ˢ univ) := fun w hw => (hs _ hw.1 _).contDiffWithinAt
  have hn : finrank ℝ E ≤ finrank ℝ ((R × R) × V) := by
    simp [E,R,V,finrank_prod]
  filter_upwards [regular_ae (space_open.prod isOpen_univ) hs' hn] with d hd
  rintro x ⟨⟨⟨hr,hz⟩,hh⟩,hk⟩
  have hm : norms x = 0 := congrArg Prod.fst hz
  have hp : Surjective (fderiv ℝ (projected P) x) :=
    projected_onto pairProjection_onto hr.2.2.2 hm (Prod.ext hh hk)
  have h₀ : L (x,d) = 0 := Prod.ext (Prod.ext hm (Prod.ext hh hk)) (congrArg (fun z => z.2) hz)
  have hrank := hd x ⟨hr,mem_univ _⟩ h₀ (system_onto (projected_smooth _).contDiffAt
    (increments_smooth hf x hr d) hp (value_control F hr hm d))
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank reflection_dims
    (f:=(fderiv ℝ (reflectionEq (extend F d)) x).toLinearMap)).mpr
  change Surjective (fderiv ℝ (reflectionEq (extend F d)) x)
  have hv := (((hs x hr d).comp x (f:=fun y => (y,d))
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have he := ((hv.fst.fst.prodMk hv.snd).prodMk hv.fst.snd.fst).prodMk hv.fst.snd.snd
  rw [show fderiv ℝ (reflectionEq (extend F d)) x = _ from he.fderiv]
  rintro ⟨⟨⟨u,v⟩,w⟩,r⟩
  obtain ⟨a,ha⟩ := hrank ((u,w,r),v)
  exact ⟨a,Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1) ha)
    (congrArg (fun z => z.2) ha)) (congrArg (fun z => z.1.2.1) ha))
    (congrArg (fun z => z.1.2.2) ha)⟩


theorem triple_ae (hf : Smooth F) :
    ∀ᵐ d ∂μ, ∀ b ∈ triples (extend F d),
      Injective (fderiv ℝ (tripleEq (extend F d)) b) := by
  let L := system constraints (extra F)
  have hs (x : Three) (hx : x ∈ space₃) (d : Coefficients) :
      ContDiffAt ℝ ∞ L (x,d) :=
    system_smooth constraints_smooth.contDiffAt (extra_smooth hf x hx d)
  have hs' : ContDiffOn ℝ ∞ L (space₃ ×ˢ univ) := fun w hw => (hs _ hw.1 _).contDiffWithinAt
  have hn : finrank ℝ Three ≤ finrank ℝ (((R × ℝ) × ℝ) × V × V) := by
    simp [Three,E,R,V,finrank_prod]
  filter_upwards [regular_ae (space₃_open.prod isOpen_univ) hs' hn] with d hd
  rintro x ⟨hr,hz⟩
  have hm : norms x.1 = 0 := congrArg (fun z => z.1.1.1) hz
  have hν : ν x.2 = 0 := congrArg (fun z => z.2.1) hz
  have hc : constraints x = 0 := Prod.ext
    (Prod.ext hm (congrArg (fun z => z.1.2) hz)) hν
  have h₀ : L (x,d) = 0 := Prod.ext hc (Prod.ext (congrArg (fun z => z.1.1.2) hz)
    (congrArg (fun z => z.2.2) hz))
  have hrank := hd x ⟨hr,mem_univ _⟩ h₀ (system_onto constraints_smooth.contDiffAt
    (extra_smooth hf x hr d) (constraints_onto hr hc) (triple_control F hr hm hν d))
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank triple_dims
    (f:=(fderiv ℝ (tripleEq (extend F d)) x).toLinearMap)).mpr
  change Surjective (fderiv ℝ (tripleEq (extend F d)) x)
  have hv := (((hs x hr d).comp x (f:=fun y => (y,d))
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have he := ((hv.fst.fst.fst.prodMk hv.snd.fst).prodMk hv.fst.fst.snd).prodMk
    (hv.fst.snd.prodMk hv.snd.snd)
  rw [show fderiv ℝ (tripleEq (extend F d)) x = _ from he.fderiv]
  rintro ⟨⟨⟨u,v⟩,w⟩,r,s⟩
  obtain ⟨a,ha⟩ := hrank (((u,w),r),v,s)
  exact ⟨a,Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.1) ha)
    (congrArg (fun z => z.2.1) ha)) (congrArg (fun z => z.1.1.2) ha))
    (Prod.ext (congrArg (fun z => z.1.2) ha) (congrArg (fun z => z.2.2) ha))⟩

theorem generic_of_eversion (he : Joined univ outward inward) :
    ∃ f, Generic f := by
  obtain ⟨F,hf,h₀,h₁⟩ := he
  obtain ⟨b,⟨hp,hc,hr,ht⟩,hb⟩ := exists_near
    ((pair_ae hf.smooth).and ((curve_ae hf.smooth).and
      ((reflected_ae hf.smooth).and (triple_ae hf.smooth)))) (valid_near hf)
  refine ⟨extend F b,ambient_smooth hf.smooth b,hb,?_,?_,hp,hc,hr,ht⟩
  · intro x
    rw [extend_off F b (by simp [I]),h₀]
    exact vec_coord _
  · intro x
    rw [extend_off F b (by simp [I]),h₁]
    change vector (-coordinates (unit x)) = _
    rw [map_neg,vec_coord]

end SphereQ.Trace
end
#print axioms SphereQ.Trace.generic_of_eversion
