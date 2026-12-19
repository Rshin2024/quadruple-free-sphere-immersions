import SphereEvents

/-!
# Time reversal and the insertion graph

At an isolated event one may apply the local replacement in either
direction. The graph defined using the actual endpoints of these
replacements therefore contains a two-way edge for each ordinary event.
-/
noncomputable section
open Set Function Filter Metric ChartMovie ChartMovie.Crossing
open scoped ContDiff Topology Manifold
namespace SphereQ

variable {F : Movie} {t a b : ℝ} {y : Y} {p : Fin 4 → S}
  {A : World →L[ℝ] Levels} {u : U}

def reverseAt (F : Movie) (t : ℝ) : Movie := fun s => F (t-s)

theorem Regular.reverseAt (h : Regular F) (t : ℝ) : Regular (SphereQ.reverseAt F t) :=
  h.retime (φ:=fun s => t-s) (contDiff_const.sub contDiff_id)

def mirror (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (ℝ × X) →L[ℝ] (ℝ × X) :=
  (-ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)

theorem mirror_twice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ℝ × X) :
    mirror X (mirror X x) = x := by simp [mirror]

theorem trace_reversal (h : Regular F) (x : S) (t : ℝ) (y : Y) (v : Patch) :
    mirror Y (fderiv ℝ (traceMap (onPatch (based (reverseAt F t) 0 y) (param x))) 0 v) =
      fderiv ℝ (traceMap (onPatch (based F t y) (param x))) 0 (mirror P v) := by
  let G := traceMap (onPatch (based F t y) (param x))
  have hd : ContDiff ℝ ∞ G := contDiff_fst.prodMk
    (spatial_smooth (h.based t y).1 x)
  have eq : traceMap (onPatch (based (reverseAt F t) 0 y) (param x)) =
      ⇑(mirror Y) ∘ G ∘ ⇑(mirror P) := by
    funext z
    simp [G,traceMap,onPatch,based,reverseAt,mirror,sub_eq_add_neg]
  have h₀ := (hd.differentiable (by simp)) (mirror P 0)
  rw [eq,fderiv_comp (f:=G ∘ ⇑(mirror P)) 0 (mirror Y).differentiableAt
    (h₀.comp 0 (mirror P).differentiableAt),
    fderiv_comp 0 h₀ (mirror P).differentiableAt,(mirror Y).fderiv,(mirror P).fderiv,
    map_zero,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mirror_twice]

theorem Ordinary.reverse (ho : Ordinary F t y p A) (h : Regular F) :
    Ordinary (reverseAt F t) 0 y p (A.comp (mirror Y)) := by
  have he : SphereQ.reverseAt F t 0 = F t := by simp [SphereQ.reverseAt]
  refine ⟨ho.distinct,?_,?_,?_,?_,ho.independent.comp
    (show LeftInverse (mirror Y) (mirror Y) from mirror_twice).injective,?_⟩
  · rw [he];exact ho.value
  · rw [he];exact ho.full
  · rw [he];exact ho.other
  · intro i v
    rw [ContinuousLinearMap.comp_apply,trace_reversal h,ho.normal]
  · intro i v hv
    apply ho.triples i
    intro j hj
    have hk := hv j hj
    simpa [mirror] using hk

def Both (u : U) (x z : Classes u) := InsertionEdge u x z ∧ InsertionEdge u z x

theorem two_way_rule (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    (ht : TransverseOn F a b) : LocalRule u F a b (Both u) := by
  intro t hi
  obtain ⟨y,p,A,ho,ε,M,hM⟩ := geometric_rule h hu hF ht t hi
  have hy : y ∈ u := ho.value 0 ▸ hF t (p 0)
  have hr := h.reverseAt t
  have hover := ho.reverse h
  have hfr : ∀ s x, reverseAt F t s x ∈ u := fun _ _ => hF _ _
  obtain ⟨N⟩ := hover.model hr M.octant
  refine ⟨y,p,A,ho,ε,M,?_⟩
  filter_upwards [self_mem_nhdsWithin,hM,N.chart,restore_window N hu hy,
    detour_properties h M hu hy hF,detour_properties hr N hu hy hfr]
    with L hL hm hn hw h₁ h₂
  change 0 < L at hL
  obtain ⟨η,he,hm⟩ := hm
  refine ⟨η,he,fun x z hx hz => ⟨hm x z hx hz,?_⟩⟩
  refine ⟨_,_,_,_,_,hr,hfr,hover,_,N,L,η,hL,he,hn.1,hw,?_,?_⟩
  · obtain ⟨hd,h0,h1,_⟩ := h₂ hL η he
    apply hz.transport
    rw [←h1]
    have hv : detour N hL he (-2) = F (t+window L) := by
      rw [h0,reverseAt];simp
    rw [← hv]
    exact Joined.of_times hd _ _
  · obtain ⟨hd,h0,h1,_⟩ := h₁ hL η he
    unfold reverseAt
    rw [zero_add,← h0]
    apply hx.transport
    rw [← h1]
    exact Joined.of_times hd _ _

theorem event_chain (h : Regular F) (hu : IsOpen u) (hF : ∀ t x, F t x ∈ u)
    {x z : Classes u} (hab : a ≤ b) (ht : TransverseOn F a b)
    (hx : At u (F a) x) (hz : At u (F b) z) :
    Chain (Both u) (times F a b).ncard x z :=
  chain_of_local h hu hF hab ht (two_way_rule h hu hF ht) hx hz

end SphereQ
end
#print axioms SphereQ.Ordinary.reverse
#print axioms SphereQ.event_chain
