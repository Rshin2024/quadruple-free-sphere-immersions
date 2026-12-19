import GPSelection

/-!
# The tilted movie has only ordinary events

Vertical monotonicity recovers the original common time of a tilted
coincidence. At that event the four conormals are pulled back by the
inverse differential of the spacetime shear. Their three-row spatial
kernels vanish by the nonzero time components selected in GPSelection.
-/

noncomputable section
open Set Filter Function ChartMovie.Crossing ChartMovie.Pasting
open scoped ContDiff Topology
namespace SphereQ.GP

variable {F : Movie} {b : Tilt} {w : World} {p : Fin 4 → S} {A : World →L[ℝ] Levels}
  {s t : ℝ} {y : Y}

/-- A vector annihilated by the three other rows must be a multiple
of the i-th inverse conormal axis. An axis with nonzero time component
has no nonzero spatial multiple. -/
theorem triples_of_axes {B : World →L[ℝ] Levels} (hi : Injective B)
    (h : ∀ i : Fin 4, ∃ v, B v = Pi.single i 1 ∧ v.1 ≠ 0) :
    SpatialTriples B := by
  intro i x hx
  obtain ⟨v,hv,ht⟩ := h i
  let r := B (0,x) i
  have he : B (0,x) = B (r • v) := by
    rw [map_smul,hv]
    funext j
    by_cases hji : j = i
    · subst j
      simp [r]
    · simp [hx j hji,hji]
  have hh : ((0 : ℝ),x) = r • v := hi he
  have hz : r * v.1 = 0 := congrArg Prod.fst hh.symm
  have hr : r = 0 := (mul_eq_zero.mp hz).resolve_right ht
  rw [hr,zero_smul] at hh
  exact congrArg Prod.snd hh

theorem transformed_normals (h : Safe F b) (hs : Smooth F)
    (hp : Coincidence (F w.1) p w.2) (ha : Independent F w.1 p A) (hd : Directions b w A) :
    ∃ B, Independent (tilted F b) (clock b w) p B ∧ SpatialTriples B := by
  let L := fderiv ℝ (warp b) w
  have hi : Injective L := by
    have hh := h.warp_rank w.1 (p 0)
    rw [hp.2 0,Prod.mk.eta] at hh
    exact hh
  have hu : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hi
  let E := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hu⟩).toContinuousLinearEquiv
  let B := A.comp (E.symm : World →L[ℝ] World)
  have hB : Injective B := ha.1.comp E.symm.injective
  have hb (v : World) : B (L v) = A v := congrArg A (E.symm_apply_apply v)
  refine ⟨B,⟨hB,?_⟩,triples_of_axes hB ?_⟩
  · intro i u
    obtain ⟨v,rfl⟩ := h.advance_onto hs (p i) (w.1,0) u
    have he := h.trace_derivative hs w.1 (p i) v
    unfold track at he
    rw [hp.2 i,Prod.mk.eta] at he
    rw [he]
    exact (congrFun (hb (tangent F w.1 (p i) v)) i).trans (ha.2 i v)
  · intro i
    obtain ⟨v,hv,ht⟩ := hd i
    exact ⟨L v,(hb v).trans hv,ht⟩

/-- There is a single original time for every preimage of a fixed point
in the new slice. This holds for the entire fibre. -/
theorem Safe.original_fibre (h : Safe F b) (hr : Smooth F) (hs : s ∈ Icc (0 : ℝ) 1)
    (hp : Coincidence (tilted F b s) p y) :
    ∃ t ∈ Icc (0 : ℝ) 1, clock b (t,y) = s ∧
      Coincidence (F t) p y ∧ ∀ x, tilted F b s x = y ↔ F t x = y := by
  let t := oldTime F b (p 0) s
  have ht : t ∈ Icc (0 : ℝ) 1 := h.old_mem hr _ hs
  have hv (x : S) (hx : tilted F b s x = y) :
      vertical b y (oldTime F b x s) = s := by
    rw [← hx]
    exact h.right hr x s
  have he : vertical b y t = s := hv (p 0) (hp.2 0)
  have hy : y ∈ swept F := (show F t (p 0) = y from hp.2 0) ▸ swept_mem F ht (p 0)
  have hh (x : S) : tilted F b s x = y ↔ F t x = y := by
    constructor
    · intro hx
      have ho := (h.vertical_mono y hy).injective ((hv x hx).trans he.symm)
      change F (oldTime F b x s) x = y at hx
      rwa [ho] at hx
    · intro hx
      have hf : track F b x t = s := by
        unfold track
        rw [hx]
        exact he
      have ho := h.left x t
      rw [hf] at ho
      rw [tilted,ho,hx]
  exact ⟨t,ht,he,⟨hp.1,fun i => (hh _).mp (hp.2 i)⟩,hh⟩

theorem Prepared.ordinary (h : Prepared F b) (hf : Stage F)
    (hs : s ∈ Icc (0 : ℝ) 1) (hp : Coincidence (tilted F b s) p y) :
    ∃ q B, Ordinary (tilted F b) s y q B := by
  obtain ⟨t,ht,hclock,hp',hh⟩ := h.safe.original_fibre hf.regular.1 hs hp
  have hw : (t,y) ∈ events F := ⟨ht,p,hp'⟩
  obtain ⟨q,A,hq,ha,hd⟩ := h.frames (t,y) hw
  obtain ⟨B,hB,htriples⟩ := transformed_normals h.safe hf.regular.1 hq ha hd
  rw [hclock] at hB
  refine ⟨q,B,⟨hq.1,fun i => (hh _).mpr (hq.2 i),
    fun x hx => hf.full ht hq x ((hh x).mp hx),?_,?_,hB.1,htriples⟩⟩
  · intro y' hy r hi he
    have hr : Coincidence (tilted F b s) r y' := ⟨hi,he⟩
    obtain ⟨t',ht',hc',hr',_⟩ := h.safe.original_fibre hf.regular.1 hs hr
    have hw' : (t',y') ∈ events F := ⟨ht',r,hr'⟩
    exact hy (congrArg Prod.snd (h.separated hw' hw (hc'.trans hclock.symm)))
  · intro i v
    rw [based_tangent]
    exact hB.2 i v

theorem Prepared.transverse (h : Prepared F b) (hf : Stage F) :
    TransverseOn (tilted F b) 0 1 := by
  intro s hs
  have hn : ¬Free (tilted F b s) := hs.2
  unfold Free at hn
  push Not at hn
  obtain ⟨y,p,hp⟩ := hn
  obtain ⟨q,A,ho⟩ := h.ordinary hf hs.1 hp
  exact ⟨y,q,A,ho⟩

theorem second_stage (h : Stage F) {u : U} (hf : ∀ t x, F t x ∈ u) :
    ∃ G : Movie, Regular G ∧ (∀ t x, G t x ∈ u) ∧ TransverseOn G 0 1 ∧
      ∀ t ∉ Ioo (0 : ℝ) 1, G t = F t := by
  obtain ⟨b,_,hb⟩ := h.prepare (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨tilted F b,hb.safe.regular h.regular,fun t x => hf (oldTime F b x t) x,
    hb.transverse h,fun _ => hb.safe.tilted_off⟩

end SphereQ.GP
end
#print axioms SphereQ.GP.second_stage
