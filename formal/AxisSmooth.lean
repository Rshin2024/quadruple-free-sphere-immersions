import AxisFill

/-! # Smooth fillers with fixed end charts -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A : Curves} {v : Velocities} {i : J}

theorem Setup.direct_smooth (h : Setup u f K g N F Q a r) (hv : Approach F K N a v)
    (i : J) : ContDiff ℝ ∞ (uncurry (direct a F Q v i)) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.smoothTransition (3*z.2-1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  exact ((contDiff_const.sub hs).smul (h.ray_smooth i)).add
    (hs.smul (((h.tip_smooth i).comp contDiff_fst).add
      ((contDiff_snd.sub contDiff_const).smul ((hv.smooth i).comp contDiff_fst))))

theorem error_smooth (h : Valid u f K) (hs : ∀ i, ContDiff ℝ ∞ (uncurry (A i)))
    (t : ℝ) (i : J) : ContDiff ℝ ∞ (errorAt A K t i) :=
  ((h.smooth i).comp (f:=fun q => (q,0)) (contDiff_id.prodMk contDiff_const)).sub
    ((hs i).comp (f:=fun q => (t,q)) (contDiff_const.prodMk contDiff_id))

theorem Setup.smooth_data (h : Setup u f K g N F Q a r) (hv : Approach F K N a v) :
    Route.SmoothData F (fill (direct a F Q v) K N) (Attachments.sites a) := by
  have hs := h.direct_smooth hv
  refine ⟨h.rooms.allowed.smooth,fun i => ?_,h.sites,h.fill_last v⟩
  exact ((hs i).add ((contDiff_const.sub contDiff_fst).smul
    ((error_smooth h.initial hs 0 i).comp contDiff_snd))).add
    (contDiff_fst.smul ((error_smooth h.terminal hs 1 i).comp contDiff_snd))

theorem straight_on_axis {s : ℝ} (hs : 0 < s)
    (h : Straight (Q t) (direction i) s (K.tube i)) (hq : |q| ≤ s) :
    K.tube i (q,0) = ray Q i t q := by
  obtain ⟨T,hT,he⟩ := h
  rw [he _ hq (by simp [hs.le]),hT.axis]; rfl

theorem fill_radial {s : ℝ} (hs : 0 < s) (h₃ : s < 1/3)
    (he : ∀ i, Straight (Q 0) (direction i) s (K.tube i) ∧
      Straight (Q 1) (direction i) s (N.tube i))
    (a : Feet) (F : Movie) (v : Velocities) (i : J) (t : ℝ) (hq : |q| ≤ s) :
    fill (direct a F Q v) K N i t q = ray Q i t q := by
  have hh (t : ℝ) := direct_small a F Q v i t (((le_abs_self q).trans hq).trans h₃.le)
  simp [fill,errorAt,hh,straight_on_axis hs (he i).1 hq,straight_on_axis hs (he i).2 hq]

theorem Setup.fill_station (h : Setup u f K g N F Q a r) (v : Velocities)
    (ht : Route.boundary t) :
    ∃ k : Kit, Valid u (F t) k ∧ (∀ i, k.stop i = 1) ∧
      (∀ i q, fill (direct a F Q v) K N i t q = k.tube i (q,0)) ∧
      k.center = origin Q t := by
  rcases ht with rfl|rfl
  · refine ⟨K,by rw [h.rooms.left];exact h.initial,h.start_stop,
      fun i => congrFun (fill_left _ _ _ i),h.rooms.start.eq_of_nhds.symm⟩
  exact ⟨N,by rw [h.rooms.right];exact h.terminal,h.end_stop,
      fun i => congrFun (fill_right _ _ _ i),h.rooms.finish.eq_of_nhds.symm⟩

def asStation (hd : ∀ i, K.stop i = 1) (z : Station) : Stations K.stop :=
  ⟨z.val,by rw [hd];exact z.property⟩

theorem at_boundary (h : Valid u (F t) K) (hd : ∀ i, K.stop i = 1)
    (he : ∀ i q, A i t q = K.tube i (q,0)) :
    Route.Compatible F A t ∧ ∀ i q, q ∈ I →
      deriv (A i t) q ≠ 0 ∧ A i t q ∈ u ∧ (0 < q → A i t q ≠ K.center) := by
  constructor
  · have hi : Injective (asStation hd) := fun _ _ e =>
      Subtype.ext (congrArg (fun z : Stations K.stop => z.val) e)
    have hh : Route.onArc A t = K.axis ∘ asStation hd := by
      funext z; exact he _ _
    rw [Route.Compatible,hh]
    exact h.compatible.restrict injective_id hi
  intro i q hq
  have eq : A i t = fun s => K.tube i (s,0) := funext (he i)
  rw [eq,axis_differential (h.smooth i)]
  have hI := h.rank i q (by rw [hd];exact hq)
  refine ⟨fun e => ?_,?_,fun hp => h.away ⟨(i,q),by rw [hd];exact ⟨hp,hq.2⟩⟩⟩
  · have hh := hI (e.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst hh : (1:ℝ) = 0)
  rcases hq.1.eq_or_lt with h0|h0
  · obtain ⟨s,hs,hh⟩ := h.straight
    obtain ⟨T,_,hr⟩ := hh i
    change K.tube i (q,0) ∈ u
    rw [← h0,hr _ (by simp [hs.le]) (by simp [hs.le]),
      show ((0,0):Section) = 0 from rfl,map_zero]
    exact h.center
  exact h.inside ⟨(i,q),by rw [hd];exact ⟨h0,hq.2⟩⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.at_boundary
