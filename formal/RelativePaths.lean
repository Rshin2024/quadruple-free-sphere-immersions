import RelativeSum

/-!
# Paths in the disk complement

The one-root case of conservation proves independence of the chosen
path to the reference point. A path in the open complement has a
smooth replacement with identical ends and zero intersections.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {B U : Set Pt} {d k : Set Plane} {g : Plane → Pt} {D K : Set Params} {G : Params → Pt}
  {x y a : Pt} {u v : ℝ}

private theorem point_count (h : Walk B d g x a u) :
    Count (.refl ℝ ℝ) univ id (fun _ => x) B d g a u := by
  have he (s : ℝ) : jac (.refl ℝ ℝ) id s = 1 := by
    rw [jac,(hasFDerivAt_id _).fderiv]
    exact LinearMap.det_id
  refine ⟨{0},fun _ => u,⟨?_,?_⟩,fun _ _ => h,?_⟩
  · simp
  · simp [he]
  · simp [he,sgn]

theorem Film.path_count (h : Film B D K G) (hb : Room B) {c : ℝ → Pt}
    (hc : ContDiff ℝ ∞ c) (hx : ∀ t ∈ time, c t ∈ air B (region D t) (slice G t))
    (ha : ∀ t ∈ time, a ∈ air B (region D t) (slice G t))
    (h0 : Walk B (region D 0) (slice G 0) (c 0) a u)
    (h1 : Walk B (region D 1) (slice G 1) (c 1) a v) : u = v := by
  have he : tracer univ (Prod.fst : ℝ × ℝ → ℝ) = {(0:ℝ)} ×ˢ time := by
    ext z
    simp [tracer]
  have H : Study B univ (Prod.fst : ℝ × ℝ → ℝ) (c ∘ Prod.snd) D K G a := by
    refine ⟨hb,isOpen_univ,contDiffOn_fst,(hc.comp contDiff_snd).contDiffOn,?_,
      fun _ hz => (hx _ hz.2.2).1,h,fun _ hz => (hx _ hz.2.2).2,ha⟩
    rw [he]
    exact isCompact_singleton.prod isCompact_Icc
  exact H.conserve (point_count h0) (point_count h1)

theorem Walk.unique (h : Sheet B d k g) (hb : Room B) (hx : x ∈ air B d g) (ha : a ∈ air B d g)
    (hu : Walk B d g x a u) (hv : Walk B d g x a v) : u = v := by
  have he (t : ℝ) : region (d ×ˢ (univ : Set ℝ)) t = d := by ext; simp [region]
  apply h.restrict.path_count (c := fun _ => x) hb contDiff_const (a := a)
  · exact fun t _ => by rw [he t]; exact hx
  · exact fun t _ => by rw [he t]; exact ha
  · rw [he]; exact hu
  · rw [he]; exact hv

def clip (t : ℝ) := Real.smoothTransition t
theorem clip_mem (t : ℝ) : clip t ∈ time :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem clip_smooth : ContDiff ℝ ∞ clip := Real.smoothTransition.contDiff

theorem clip_zero {t : ℝ} (ht : t ≤ 0) : clip t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht
theorem clip_one {t : ℝ} (ht : 1 ≤ t) : clip t = 1 :=
  Real.smoothTransition.one_of_one_le ht

def Runs (U : Set Pt) (x y : Pt) := ∃ c, Route U x y c

theorem Runs.trans (h : Runs U x y) (h' : Runs U y a) : Runs U x a := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨e,he⟩ := h'
  let r := fun t => c (clip (4*t)) + (e (clip (4*t-3)) - y)
  have hr : ContDiff ℝ ∞ r :=
    (hc.smooth.comp (clip_smooth.comp (contDiff_const.mul contDiff_id))).add
      ((he.smooth.comp (clip_smooth.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const)
  refine ⟨r,hr,?_,?_,?_⟩
  · simp [r,clip_zero (by norm_num : -(3:ℝ) ≤ 0),clip_zero le_rfl,hc.start,he.start]
  · unfold r
    rw [clip_one (by norm_num : (1:ℝ) ≤ 4*1),clip_one (by norm_num : (1:ℝ) ≤ 4*1-3),
      hc.finish,he.finish,add_sub_cancel]
  intro t _
  rcases le_total t (1/2) with ht|ht
  · simp only [r,clip_zero (by linarith : 4*t-3 ≤ 0),he.start,sub_self,add_zero]
    exact hc.inside (clip_mem _)
  simp only [r,clip_one (by linarith : 1 ≤ 4*t),hc.finish,add_sub_cancel]
  exact he.inside (clip_mem _)

theorem Runs.symm (h : Runs U x y) : Runs U y x := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun t => c (1-t),hc.smooth.comp (contDiff_const.sub contDiff_id),
    by simpa using hc.finish,by simpa using hc.start,?_⟩
  exact fun t ht => hc.inside (show 1-t ∈ time from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)

theorem runs_of_joined (hu : IsOpen U) (h : JoinedIn U x y) : Runs U x y := by
  obtain ⟨p,hp⟩ := h
  let T := {t | Runs U x (p t)}
  have hn (t) : ∀ᶠ s in 𝓝 t, Runs U (p t) (p s) := by
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hp t))
    filter_upwards [(p.continuous.tendsto t).eventually_mem (ball_mem_nhds _ hr)] with s hs
    have h' := Room.line (B := ball (p t) r) ⟨isOpen_ball,convex_ball _ _⟩
      (mem_ball_self hr) hs
    exact ⟨_,h'.smooth,h'.start,h'.finish,fun _ hw => hb (h'.inside hw)⟩
  have hcl : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hn t] with s hs
      exact fun h => ht (Runs.trans h hs.symm)
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hn t] with s hs
    exact Runs.trans ht hs
  have h0 : 0 ∈ T := by
    change Runs U x (p 0)
    rw [p.source]
    exact ⟨fun _ => x,contDiff_const,rfl,rfl,fun _ _ => by simpa using hp 0⟩
  have h1 : Runs U x (p 1) :=
    (show 1 ∈ T by rw [hcl.eq_univ ⟨0,h0⟩];exact mem_univ _)
  rwa [p.target] at h1

theorem Walk.free (h : Sheet B d k g) (hb : Room B)
    (hj : JoinedIn (air B d g) x a) : Walk B d g x a 0 := by
  obtain ⟨c,hc⟩ := runs_of_joined (h.air_open hb) hj
  refine ⟨c,∅,⟨hc.smooth,hc.start,hc.finish,fun _ hs => (hc.inside hs).1⟩,⟨?_,?_⟩,
    by simp [indexSum]⟩
  · rintro ⟨q,s⟩
    refine ⟨fun h => (Finset.notMem_empty _ h).elim,?_⟩
    rintro ⟨⟨hq,hs,h's⟩,hz⟩
    exact ((hc.inside (show s ∈ time from ⟨hs.le,h's.le⟩)).2
      ⟨q,hq,sub_eq_zero.mp hz⟩).elim
  · simp

end SphereQ.Relative
end
