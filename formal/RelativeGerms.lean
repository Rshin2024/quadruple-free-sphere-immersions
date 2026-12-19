import RelativeDisks

/-!
# Independence of smooth extensions outside the parameter disks

Only values on the open parameter disks are used for the endpoint
obstruction. The derivatives, side witnesses, and signed ambient sums
there agree for any two choices of exterior parametrization.
-/

noncomputable section
open Set Filter Function MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

structure Matches (R u : ℝ) (f : TripleMap) (g : Plane → Pt)
    (f' : TripleMap) (g' : Plane → Pt) : Prop where
  first : ∀ i, EqOn (f i) (f' i) (footprint R 0)
  last : EqOn g g' (footprint R u)

variable {R u : ℝ} {f f' : TripleMap} {g g' : Plane → Pt} {p : TripleSource}
  {q : Plane} {B : Set Pt} {x v : Pt} {d : Set Plane} {r ε : ℝ}

theorem Matches.symm (h : Matches R u f g f' g') : Matches R u f' g' f g :=
  ⟨fun i => (h.first i).symm,h.last.symm⟩

theorem footprint_open (R u : ℝ) : IsOpen (footprint R u) := by
  rw [footprint_ball]; exact Metric.isOpen_ball

theorem on_footprint {k l : Plane → Pt} (h : EqOn k l (footprint R u))
    (hq : q ∈ footprint R u) : k =ᶠ[𝓝 q] l :=
  ((footprint_open R u).eventually_mem hq).mono (fun _ hr => h hr)

theorem Matches.difference (h : Matches R u f g f' g') (hp : p ∈ places (firstDomains R)) :
    Relative.difference f p = Relative.difference f' p := by
  rw [Relative.difference,Relative.difference,h.first 0 (hp 0),h.first 1 (hp 1),h.first 2 (hp 2)]

theorem Matches.ordered (h : Matches R u f g f' g') (hp : p ∈ places (firstDomains R))
    (c : Fin 3 → ℝ) : MarkedLabels.ordered f c p = MarkedLabels.ordered f' c p := by
  have he (i) : normal f i (p i) = normal f' i (p i) := by
    rw [normal,normal,(on_footprint (h.first i) (hp i)).fderiv_eq]
  simp only [MarkedLabels.ordered,he]

theorem Matches.transverse (h : Matches R u f g f' g') (ht : Transverse R u f' g') :
    Transverse R u f g := by
  constructor
  · intro i p hp q hq he
    exact ht.first i hp hq (((h.first i hp).symm.trans he).trans (h.first i hq))
  · intro p hp q hq he
    exact ht.last hp hq (((h.last hp).symm.trans he).trans (h.last hq))
  · intro q hq
    rw [(on_footprint h.last hq).fderiv_eq]
    exact ht.regular q hq
  intro p hp hz
  rw [h.ordered hp]
  exact ht.det _ hp ((h.difference hp).symm.trans hz)

theorem same_bridge {p' : Plane} (hd : IsOpen d) (hg : EqOn g g' d) (h : Bridge B d g p' v r) :
    Bridge B d g' p' v r := by
  have he (t) : offset g' p' v t = offset g p' v t := by rw [offset,offset,hg h.source]
  have hf : g =ᶠ[𝓝 p'] g' := (hd.eventually_mem h.source).mono fun _ hu => hg hu
  refine ⟨h.source,?_,h.pos,fun t ht => by rw [he]; exact h.inside t ht,?_⟩
  · rw [normal4,← hf.fderiv_eq]
    exact h.transverse
  intro q hq t ht hz
  exact h.unique q hq t ht ((hg hq).trans (hz.trans (he t)))

theorem same_side (hd : IsOpen d) (hg : EqOn g g' d) (h : Side B d g ε x) :
    Side B d g' ε x := by
  obtain ⟨p,v,r,hp,hs,hx⟩ := h
  have hf : g =ᶠ[𝓝 p] g' := (hd.eventually_mem hp.source).mono fun _ hu => hg hu
  refine ⟨p,v,r,same_bridge hd hg hp,?_,?_⟩
  · rw [normal4,← hf.fderiv_eq]; exact hs
  rw [air,← hg.image_eq,offset,← hg hp.source]
  exact hx

theorem Matches.indicator (h : Matches R u f g f' g') (B : Set Pt) (ε : ℝ) (x : Pt) :
    Relative.indicator B (footprint R u) g ε x = Relative.indicator B (footprint R u) g' ε x := by
  have he : Side B (footprint R u) g ε x ↔ Side B (footprint R u) g' ε x :=
    ⟨same_side (footprint_open _ _) h.last,same_side (footprint_open _ _) h.last.symm⟩
  unfold Relative.indicator
  by_cases hs : Side B (footprint R u) g ε x
  · rw [if_pos hs,if_pos (he.mp hs)]
  rw [if_neg hs,if_neg (he.not.mp hs)]

theorem Matches.common (h : Matches R u f g f' g') (x : Pt) :
    Common (firstDomains R) f x ↔ Common (firstDomains R) f' x := by
  unfold Common firstDomains
  exact forall_congr' fun i => by rw [(h.first i).image_eq]

theorem Matches.diskWeight (h : Matches R u f g f' g') (ht : Transverse R u f' g')
    (c : Fin 3 → ℝ) (ε : ℝ) :
    Relative.diskWeight R u f g c ε = Relative.diskWeight R u f' g' c ε := by
  classical
  apply finsum_congr
  intro z
  by_cases hx : Common (firstDomains R) f z
  · obtain ⟨p,hp,hz,he⟩ := (common_iff _ _ _).mp hx
    have hz' := (h.difference hp).symm.trans hz
    have he' : image3 f' p = z := (h.first 2 (hp 2)).symm.trans he
    have h₁ := term_at (h.transverse ht).first hp hz (sphereBall R) (footprint R u) g c ε
    have h₂ := term_at ht.first hp hz' (sphereBall R) (footprint R u) g' c ε
    rw [he,h.ordered hp,h.indicator] at h₁
    rw [he'] at h₂
    exact h₁.trans h₂.symm
  rw [term,if_neg hx,term,if_neg ((h.common z).not.mp hx)]

end SphereQ.Relative
end
