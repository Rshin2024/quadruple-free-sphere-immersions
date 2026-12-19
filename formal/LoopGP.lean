import LoopData
import RoomInverse

/-!
# Relative general position in a prescribed formal path class

The polynomial variation and the tilt both run along small line segments
in their parameter spaces. The tilted time is smooth jointly in that
segment parameter, by the inverse theorem for the full triangular map.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


open GP

variable {F G : Movie} {b : Tilt} {B : Coeff} {f g : Map}

theorem box_of_charts {J : Params → Map} (h : ∀ x, ContDiff ℝ ∞
    (fun z : Params × P => J z.1 (param x z.2))) :
    ContMDiff Box 𝓘(ℝ,Y) ∞ (uncurry J) := by
  rintro ⟨z,x⟩
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt]
  have hR : range Box = (univ : Set (Params × P)) := range_id
  rw [hR,contDiffWithinAt_univ]
  exact (h x).contDiffAt

def ramp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (s : ℝ) :=
  Real.smoothTransition s • v

theorem ramp_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ContDiff ℝ ∞ (ramp v) := Real.smoothTransition.contDiff.smul contDiff_const

theorem ramp_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Prop}
    (h : ∀ᶠ v in 𝓝 (0:E), P v) : ∀ᶠ v in 𝓝 (0:E), ∀ s, P (ramp v s) := by
  obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:E) hr] with v hv s
  apply hp
  rw [dist_zero_right,ramp,norm_smul_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
    (mem_ball_zero_iff.mp hv)

theorem polynomial_rel (hf : Regular F) (h : ∀ s, Regular (vary F (ramp B s))) :
    Equivalent F (vary F B) := by
  let H := fun z : Params => vary F (ramp B z.1) z.2
  refine ⟨H,?_,fun z => (h _).2 _,?_,?_,?_,?_⟩
  · apply box_of_charts
    intro x
    exact (vary_joint hf.1 x).comp
      ((((ramp_smooth B).comp contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
  · intro t;simp [H,ramp,vary_zero]
  · intro t;simp [H,ramp]
  · intro s;exact vary_off F _ (by simp)
  · intro s;exact vary_off F _ (by simp)

abbrev Domain := ℝ × ℝ × P

def speed (F : Movie) (b : Tilt) (x : S) (z : Domain) :=
  track F (ramp b z.2.1) (param x z.2.2) z.1

def onward (F : Movie) (b : Tilt) (x : S) (z : Domain) : Domain := (speed F b x z,z.2)
def returnTime (F : Movie) (b : Tilt) (x : S) (z : Domain) : Domain :=
  (oldTime F (ramp b z.2.1) (param x z.2.2) z.1,z.2)

theorem speed_smooth (hf : Smooth F) (b : Tilt) (x : S) :
    ContDiff ℝ ∞ (speed F b x) := by
  have ht : ContDiff ℝ ∞ (fun z : Domain => (z.1,F z.1 (param x z.2.2))) :=
    contDiff_fst.prodMk ((spatial_smooth hf x).comp (contDiff_fst.prodMk contDiff_snd.snd))
  exact contDiff_fst.add (((ramp_smooth b).comp contDiff_snd.fst).clm_apply
    (weighted_smooth.comp ht))

theorem shift_smooth (hf : Smooth F) (h : ∀ s, Safe F (ramp b s)) (x : S) :
    ContDiff ℝ ∞ (returnTime F b x) := by
  apply Rooms.smooth_inverse (f:=onward F b x)
  · exact (speed_smooth hf b x).prodMk contDiff_snd
  · intro z
    exact triangular_rank ((speed_smooth hf b x).differentiable (by simp) z)
      ((h z.2.1).source (param x z.2.2) z.1)
  · exact fun z => Prod.ext ((h z.2.1).left (param x z.2.2) z.1) rfl
  · exact fun z => Prod.ext ((h z.2.1).right hf (param x z.2.2) z.1) rfl

theorem tilted_rel (hf : Regular F) (h : ∀ s, Safe F (ramp b s)) : Equivalent F (tilted F b) := by
  let H := fun z : Params => tilted F (ramp b z.1) z.2
  refine ⟨H,?_,fun z => ((h _).regular hf).2 _,?_,?_,?_,?_⟩
  · apply box_of_charts
    intro x
    have hs : ContDiff ℝ ∞ (fun z : Params × P => (z.1.2,z.1.1,z.2)) :=
      contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd)
    exact (spatial_smooth hf.1 x).comp (((shift_smooth hf.1 h x).comp hs).fst.prodMk contDiff_snd)
  · intro t
    funext x
    have he : track F (ramp b 0) x t = t := by simp [ramp,track,GP.clock]
    have ho := (h 0).left x t
    rw [he] at ho
    simp [H,tilted,ho]
  · intro t;simp [H,ramp]
  · intro s;exact (h s).tilted_off (by simp)
  · intro s;exact (h s).tilted_off (by simp)

theorem generic_rel (hf : Regular F) (h0 : Free (F 0)) (h1 : Free (F 1)) :
    ∃ G : Movie, Regular G ∧ TransverseOn G 0 1 ∧
      (∀ t ∉ Ioo (0:ℝ) 1, G t = F t) ∧ Equivalent F G := by
  obtain ⟨B,hB,hr,_,h4,h5⟩ := polynomial_step hf isOpen_univ (fun _ _ => mem_univ _)
    _ (ramp_near (vary_regular hf))
  let H := vary F B
  have he (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) : H t = F t := vary_off F B ht
  have hs : Stage H :=
    ⟨hr,by rw [he 0 (by simp)];exact h0,by rw [he 1 (by simp)];exact h1,h4,h5⟩
  obtain ⟨b,hb,hp⟩ := hs.prepare (ramp_near (safe_near hr.1))
  exact ⟨tilted H b,hp.safe.regular hr,hp.transverse hs,
    fun t ht => (hp.safe.tilted_off ht).trans (he t ht),
    (polynomial_rel hf hB).trans (tilted_rel hr hb)⟩

theorem realize_generic (hf : Good univ f) (hg : Good univ g) {A : Family} (h : Field A)
    (h0 : A 0 = derivative f) (h1 : A 1 = derivative g) :
    ∃ F : Movie, Regular F ∧ Frozen F f g ∧ TransverseOn F 0 1 ∧ Rel A (slopes F) := by
  obtain ⟨F,hF,hf',hr⟩ := realize hf.imm hg.imm h h0 h1
  obtain ⟨G,hG,hg',he,hs⟩ := generic_rel hF
    (by rw [hf'.1 0 le_rfl];exact hf.free) (by rw [hf'.2 1 le_rfl];exact hg.free)
  exact ⟨G,hG,⟨fun t ht => (he t (fun h => ht.not_gt h.1)).trans (hf'.1 t ht),
    fun t ht => (he t (fun h => ht.not_gt h.2)).trans (hf'.2 t ht)⟩,hg',hr.trans hs.related⟩

end SphereQ.Loops
end
#print axioms SphereQ.Loops.realize_generic
