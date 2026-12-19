import SleeveGram
import SleeveFilling

/-!
# Selecting the moving Euclidean ports

Pull the filled chart into the moving room coordinates. The derivative
on the first axis vector is now the same unit vector at every time.
Gram-Schmidt preserves both prescribed end collars exactly.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


variable {d : Y} {M Q : ℝ → Full} {t : ℝ}

structure PortPath (d : Y) (M Q : ℝ → Full) : Prop where
  smooth : ContDiff ℝ ∞ Q
  Eucl : ∀ t ∈ I, ∃ T : Port, Euclidean d T ∧ Q t = T.toContinuousLinearMap
  fixed : ∀ t ∈ I, ∀ T : Port, Euclidean d T → M t = T.toContinuousLinearMap → Q t = M t
  rank : ∀ t ∈ I, ∀ s ∈ I, Injective ((1-s) • M t + s • Q t)

theorem PortPath.axis (h : PortPath d M Q) (ht : t ∈ I) (q : ℝ) :
    Q t (q,0) = q • d := by
  obtain ⟨T,hT,he⟩ := h.Eucl t ht
  rw [he]
  exact hT.axis _

theorem port_path (hM : ContDiff ℝ ∞ M) (hd : MarkedDisks.normSq d = 1)
    (hi : ∀ t ∈ I, Injective (M t)) (ha : ∀ t ∈ I, M t axis0 = d) :
    ∃ Q, PortPath d M Q := by
  let a := fun t => col (M t) axis0
  let u := fun t => col (M t) axis1
  let v := fun t => col (M t) axis2
  have hvec (z : Section) : ContDiff ℝ ∞ (fun t => col (M t) z) :=
    vector.contDiff.comp (hM.clm_apply contDiff_const)
  have h (t : ℝ) (ht : t ∈ I) : Independent (a t) (u t) (v t) := independent (hi t ht)
  obtain ⟨x,y,hx,hy,hxy⟩ := orthogonal_fields (hvec axis0) (hvec axis1) (hvec axis2) h
  let Q := fun t => form (a t) (x t) (y t)
  refine ⟨Q,form_smooth (hvec axis0) hx hy,?_,?_,?_⟩
  · intro t ht
    have h1 : ⟪a t,a t⟫ = 1 := by
      unfold a col
      rw [ha t ht,length,hd]
    have hf : UnitFrame (a t) (x t) (y t) := by
      rw [(hxy t ht).1,(hxy t ht).2]
      exact (h t ht).frame h1
    have hin : Injective (Q t) := by
      unfold Q
      rw [(hxy t ht).1,(hxy t ht).2]
      exact form_inj ((h t ht).upper.independent (h t ht))
    obtain ⟨T,hT⟩ := full_invertible hin
    have he : Q t = T.toContinuousLinearMap := hT.symm
    refine ⟨T,⟨?_,?_⟩,he⟩
    · intro z
      change MarkedDisks.normSq (T.toContinuousLinearMap z) = _
      rw [← he]
      exact hf.length z
    · intro q
      change T.toContinuousLinearMap (q,0) = _
      rw [← he]
      simp [Q,form_apply,a,col,ha t ht]
  · intro t ht T hT hmt
    have hu : UnitFrame (a t) (u t) (v t) := by
      unfold a u v
      rw [hmt]
      exact hT.unit_frame
    unfold Q
    rw [(hxy t ht).1,(hxy t ht).2,hu.fixed.1,hu.fixed.2]
    exact reconstruct _
  · intro t ht s hs
    unfold Q
    rw [(hxy t ht).1,(hxy t ht).2]
    exact upper_rank (hi t ht) (h t ht).upper hs

def pulled (room : Room) (B : Solid) (t : ℝ) (z : Section) :=
  (room t).toLocal (B t z)

def initial (G : Solid) (t : ℝ) : Full := fderiv ℝ (G t) 0

variable {A : Axis} {H : Foot} {B₀ B₁ B : Chart} {room : Room} {d : Y}
    {b c t q : ℝ}

variable {G : Solid}

theorem initial_smooth (h : ContDiff ℝ ∞ (uncurry G)) : ContDiff ℝ ∞ (initial G) :=
  h.fderiv contDiff_const (by simp)

theorem straight_initial (hb : 0 < b) (B : Chart) (T : Port) (C : WallSwitch.Ambient)
    (hg : ∀ z : Section, |z.1| ≤ b → ‖z.2‖ ≤ b → B z = C.toWorld (T z)) :
    fderiv ℝ (C.toLocal ∘ B) 0 = T.toContinuousLinearMap := by
  have he : C.toLocal ∘ B =ᶠ[𝓝 0] ⇑T := by
    filter_upwards [ball_mem_nhds (0:Section) hb] with z hz
    have h := mem_ball_zero_iff.mp hz
    rw [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at h
    rw [Function.comp_apply,hg _ h.1.le h.2.le,C.left]
  rw [he.fderiv_eq]
  exact T.toContinuousLinearMap.fderiv

theorem pulled_smooth (h : Input A H B₀ B₁ room d b c) (hg : Filling A H B₀ B₁ c G) :
    ContDiff ℝ ∞ (uncurry (pulled room G)) :=
  h.local_map.comp (contDiff_fst.prodMk hg.smooth)

theorem pulled_axis (h : Input A H B₀ B₁ room d b c) (hg : Filling A H B₀ B₁ c G)
    (ht : t ∈ I) (hq : q ∈ I) (hb : |q| ≤ b) :
    pulled room G t (q,0) = q • d := by
  rw [pulled,hg.axis _ ht _ hq,h.start t ht q hb,(room t).left]

theorem pulled_rank (room : Room) (hg : Filling A H B₀ B₁ c G)
    (ht : t ∈ I) (hq : q ∈ I) : Injective (fderiv ℝ (pulled room G t) (q,0)) :=
  WallSwitch.rank_comp (slice_smooth hg.smooth t).contDiffAt
    (room t).inverse_smooth.contDiffAt (hg.rank t ht q hq) ((room t).backwards.rank _)

theorem initial_axis (h : Input A H B₀ B₁ room d b c) (hg : Filling A H B₀ B₁ c G)
    (ht : t ∈ I) : initial (pulled room G) t axis0 = d := by
  let f := pulled room G t
  let j := ContinuousLinearMap.inl ℝ ℝ P
  have hf := slice_smooth (pulled_smooth h hg) t
  have hd := ((hf.differentiable (by simp) 0).hasFDerivAt.comp 0 (f:=⇑j) j.hasFDerivAt)
  have hu := uniqueDiffOn_Icc (lt_min zero_lt_one h.start_pos) 0
    (left_mem_Icc.mpr (le_min zero_le_one h.start_pos.le))
  have he : EqOn (f ∘ j) (ContinuousLinearMap.toSpanSingleton ℝ d) (Icc 0 (min 1 b)) := by
    intro q hq
    exact pulled_axis (q:=q) h hg ht ⟨hq.1,(le_min_iff.mp hq.2).1⟩
      (by rw [abs_of_nonneg hq.1];exact (le_min_iff.mp hq.2).2)
  have h' := hu.eq hd.hasFDerivWithinAt
    ((ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt.hasFDerivWithinAt.congr he
      (he (left_mem_Icc.mpr (le_min zero_le_one h.start_pos.le))))
  exact (DFunLike.congr_fun h' (1:ℝ)).trans (one_smul ℝ d)

theorem select_ports (h : Input A H B₀ B₁ room d b c) (hg : Filling A H B₀ B₁ c G) :
    ∃ Q, PortPath d (initial (pulled room G)) Q :=
  port_path (initial_smooth (pulled_smooth h hg)) h.unit
    (fun _ ht => pulled_rank room hg ht zero_mem) (fun _ ht => initial_axis h hg ht)

end SphereQ.Sleeves
end
