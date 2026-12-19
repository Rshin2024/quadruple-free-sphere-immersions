import RelativeFilm

/-!
# Conservation with paths to a common reference point

A transverse endpoint may choose a different path at each root. The
weight of that root is its local sign times the signed intersections
of this path with the fourth sheet. The formula applies also when the
motion is singular at interior times.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B : Set Pt} {H : Set (E × ℝ)} {X : E × ℝ → Pt} {f : E × ℝ → Z}
  {D K : Set Params} {G : Params → Pt} {a : Pt}
  {ρ : (E × ℝ) × ℝ → Pt} {e : Z ≃L[ℝ] E} {t W : ℝ}

def Count (e : Z ≃L[ℝ] E) (U : Set E) (r : E → Z) (x : E → Pt)
    (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (a : Pt) (W : ℝ) : Prop :=
  ∃ (s : Finset E) (w : E → ℝ), Simple e U r s ∧
    (∀ p ∈ s, Walk B d g (x p) a (w p)) ∧
    ∑ p ∈ s, sgn (jac e r p) * w p = W

def Tally (e : Z ≃L[ℝ] E) (U : Set E) (r : E → Z)
    (d : Set Plane) (g : Plane → Pt) (γ : E → ℝ → Pt) (W : ℝ) :=
  ∃ (s : Finset E) (w : E → ℝ), Simple e U r s ∧
    (∀ p ∈ s, ∃ b, Simple eTest (testDomain d) (test g (γ p)) b ∧
      indexSum eTest (test g (γ p)) b = w p) ∧
    ∑ p ∈ s, sgn (jac e r p) * w p = W

theorem choose_paths {U : Set E} {r : E → Z} {x : E → Pt}
    {d : Set Plane} {g : Plane → Pt} (h : Count e U r x B d g a W) :
    ∃ (s : Finset E) (γ : E → ℝ → Pt), Simple e U r s ∧
      (∀ p ∈ s, Route B (x p) a (γ p)) ∧
      ∀ (γ' : E → ℝ → Pt), (∀ p ∈ s, γ' p = γ p) → Tally e U r d g γ' W := by
  classical
  obtain ⟨s,w,hs,hw,hc⟩ := h
  unfold Walk at hw
  choose! γ b hγ hb hi using hw
  refine ⟨s,γ,hs,hγ,fun γ' he => ⟨s,w,hs,?_,hc⟩⟩
  intro p hp
  rw [he p hp]
  exact ⟨b p,hb p hp,hi p hp⟩

theorem Study.slice_smooth (h : Study B H f X D K G a) (t : ℝ) :
    ContDiffOn ℝ ∞ (slice f t) (region H t) :=
  h.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => hx)

theorem Study.region_open (h : Study B H f X D K G a) (t : ℝ) : IsOpen (region H t) :=
  h.opened.preimage (continuous_id.prodMk continuous_const)

theorem Study.slice_compact (h : Study B H f X D K G a) (ht : t ∈ time) :
    IsCompact {p | p ∈ region H t ∧ slice f t p = 0} := by
  have he : {p | p ∈ region H t ∧ slice f t p = 0} = region (tracer H f) t := by
    ext x
    exact ⟨fun h' => ⟨h'.1,h'.2,ht⟩,fun h' => ⟨h'.1,h'.2.1⟩⟩
  rw [he]
  exact compact_region h.compact t

variable [FiniteDimensional ℝ E]

theorem Study.survey_sum (h : Study B H f X D K G a) (hρ : Field B H (tracer H f) X a ρ)
    (hw : Tally e (region H t) (slice f t) (region D t) (slice G t)
      (fun p s => ρ ((p,t),s)) W) :
    ∃ b, Simple (e.prodCongr eTest) (region (window H D) t) (slice (survey f G ρ) t) b ∧
      indexSum (e.prodCongr eTest) (slice (survey f G ρ) t) b = W := by
  obtain ⟨s,w,hs,hw,he⟩ := hw
  have hf (p) (hp : p ∈ region H t) : DifferentiableAt ℝ (slice f t) p :=
    ((h.slice_smooth t).contDiffAt ((h.region_open t).mem_nhds hp)).differentiableAt (by simp)
  have hg (p) (hp : p ∈ region H t) (q) (hq : q ∈ testDomain (region D t)) :
      DifferentiableAt ℝ (slice (ray G ρ) t) (p,q) := by
    have hx : ((p,q),t) ∈ window H D := ⟨hp,hq.1,hq.2⟩
    have hh := (h.ray_smooth hρ).contDiffAt (h.window_open.mem_nhds hx)
    exact (hh.comp (p,q) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  rw [← he]
  exact layered_sum hs hf hg (d := eTest) hw

theorem Study.fit (h : Study B H f X D K G a)
    {u v : ℝ} (h0 : Count e (region H 0) (slice f 0) (slice X 0)
      B (region D 0) (slice G 0) a u)
    (h1 : Count e (region H 1) (slice f 1) (slice X 1)
      B (region D 1) (slice G 1) a v) :
    ∃ ρ, Field B H (tracer H f) X a ρ ∧
      Tally e (region H 0) (slice f 0) (region D 0) (slice G 0) (fun p s => ρ ((p,0),s)) u ∧
      Tally e (region H 1) (slice f 1) (region D 1) (slice G 1) (fun p s => ρ ((p,1),s)) v := by
  classical
  obtain ⟨s,γ,hs,hγ,hγ'⟩ := choose_paths h0
  obtain ⟨r,δ,hr,hδ,hδ'⟩ := choose_paths h1
  let J := s.image (fun p => (p,(0:ℝ))) ∪ r.image (fun p => (p,(1:ℝ)))
  let η := fun u : E × ℝ => if u.2 = 0 then γ u.1 else δ u.1
  have hJ (z) (hz : z ∈ J) : z ∈ tracer H f ∧ Route B (X z) a (η z) := by
    rcases Finset.mem_union.mp hz with hx|hx
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu,he⟩ := (hs.roots p).mp hp
      exact ⟨⟨hu,he,le_rfl,zero_le_one⟩,by simpa [η,slice] using hγ p hp⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu,he⟩ := (hr.roots p).mp hp
      exact ⟨⟨hu,he,zero_le_one,le_rfl⟩,by simpa [η,slice] using hδ p hp⟩
  obtain ⟨ρ,hρ,hη⟩ := extend_routes h.room h.opened (fun _ hz => hz.1) h.present h.inside
    (h.refuge 0 ⟨le_rfl,zero_le_one⟩).1 J (fun z hz => (hJ z hz).1)
    (fun z hz => (hJ z hz).2)
  refine ⟨ρ,hρ,hγ' _ ?_,hδ' _ ?_⟩
  · intro p hp
    simpa [η] using hη (p,0) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
  · intro p hp
    simpa [η] using hη (p,1) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))

variable [FiniteDimensional ℝ Z]

theorem Study.conserve (h : Study B H f X D K G a)
    {u v : ℝ} (h0 : Count e (region H 0) (slice f 0) (slice X 0)
      B (region D 0) (slice G 0) a u)
    (h1 : Count e (region H 1) (slice f 1) (slice X 1)
      B (region D 1) (slice G 1) a v) : u = v := by
  obtain ⟨ρ,hρ,hu,hv⟩ := h.fit h0 h1
  obtain ⟨s,hs,he⟩ := h.survey_sum hρ hu
  obtain ⟨r,hr,he'⟩ := h.survey_sum hρ hv
  exact he.symm.trans ((conservation h.window_open (h.survey_smooth hρ)
    (h.survey_compact hρ) hs hr).trans he')

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Study.conserve
