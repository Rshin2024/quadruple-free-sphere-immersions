import MarkedTimeData

/-!
# Making a single spacetime crossing ordinary

The time shear is strictly increasing both on material trajectories
and on each vertical line through the swept region. It preserves the
actual fourfold fibre and its uniqueness. A choice transverse to the
four inverse conormal axes makes all spatial triples independent.
-/
noncomputable section
open Set Function Filter ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.MarkedTime
open GP

variable {F : Movie} {p : Fin 4 → S} {t : ℝ} {y : Y} {b : Tilt}
  {u : U} {x z : Classes u}

namespace Crossing

theorem normals (c : Crossing F t y p) (hf : Regular F) :
    ∃ A, Independent F t p A := by
  choose N hN using fun i => conormal (GP.tangent F t (p i)) (tangent_injective hf t (p i))
  let A := ContinuousLinearMap.pi N
  refine ⟨A,?_,fun i v => (hN i _).mpr ⟨v,rfl⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  exact c.tangent w fun i => (hN i w).mp (congrFun hw i)

theorem tilt (c : Crossing F t y p) (hf : Regular F) {P : Tilt → Prop}
    (hp : ∀ᶠ b in 𝓝 0, P b) :
    ∃ b A, P b ∧ Safe F b ∧ Independent F t p A ∧ Directions b (t,y) A := by
  obtain ⟨A,hA⟩ := c.normals hf
  have hs : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank_world
      (f:=A.toLinearMap)).mp hA.1
  choose v hv using fun i : Fin 4 => hs (Pi.single i 1)
  let w := (t,y)
  let d := fun i => fderiv ℝ scaled w (v i)
  have hd (i) : d i ≠ 0 := by
    intro hz
    have he : v i = 0 := scaled_rank (w:=w) c.interior (hz.trans (map_zero _).symm)
    have h := congrFun (hv i) i
    rw [he,map_zero,Pi.single_eq_same] at h
    exact zero_ne_one h
  obtain ⟨b,⟨hb,hb'⟩,hm⟩ := choose_tilt d hd (hp.and (safe_near hf.1))
  exact ⟨b,A,hb,hb',hA,fun i => ⟨v i,hv i,by rw [warp_time]; exact hm i⟩⟩

theorem shifted (c : Crossing F t y p) (hb : Safe F b) :
    clock b (t,y) ∈ Ioo (0:ℝ) 1 ∧ Coincidence (tilted F b (clock b (t,y))) p y := by
  have he (i) : track F b (p i) t = clock b (t,y) := by rw [track,c.value]
  have h₀ : track F b (p 0) 0 = 0 := clock_off _ _ (by simp)
  have h₁ : track F b (p 0) 1 = 1 := clock_off _ _ (by simp)
  have hh := hb.track_mono (p 0)
  refine ⟨⟨h₀.symm.trans_lt ((hh c.interior.1).trans_eq (he 0)),
    (he 0).symm.trans_lt ((hh c.interior.2).trans_eq h₁)⟩,c.distinct,?_⟩
  intro i
  rw [← he i,tilted,hb.left,c.value]

theorem only (c : Crossing F t y p) (hf : Regular F) (hb : Safe F b)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {q : Fin 4 → S} {w : Y}
    (hq : Coincidence (tilted F b s) q w) :
    s = clock b (t,y) ∧ w = y ∧ ∀ x, tilted F b s x = w ↔ F t x = y := by
  obtain ⟨r,hr,he,h,hh⟩ := hb.original_fibre hf.1 hs hq
  obtain ⟨rfl,rfl⟩ := c.unique r hr w q h
  exact ⟨he.symm,rfl,hh⟩

theorem single (c : Crossing F t y p) (hf : Regular F) (hb : Safe F b) :
    times (tilted F b) 0 1 = {clock b (t,y)} := by
  ext s
  constructor
  · rintro ⟨hs,hn⟩
    change ¬Free _ at hn
    unfold Free at hn
    push Not at hn
    obtain ⟨w,q,hq⟩ := hn
    exact (c.only hf hb hs hq).1
  · intro h
    rw [mem_singleton_iff.mp h]
    obtain ⟨ht,hp⟩ := c.shifted hb
    exact ⟨Ioo_subset_Icc_self ht,fun h => h y p hp⟩

theorem ordinary (c : Crossing F t y p) (hf : Regular F) (hb : Safe F b)
    {A : World →L[ℝ] Levels} (ha : Independent F t p A) (hd : Directions b (t,y) A) :
    ∃ B, Ordinary (tilted F b) (clock b (t,y)) y p B := by
  obtain ⟨B,hB,htr⟩ := transformed_normals hb hf.1 (w:=(t,y)) ⟨c.distinct,c.value⟩ ha hd
  obtain ⟨ht,hp⟩ := c.shifted hb
  have hi := Ioo_subset_Icc_self ht
  have hh := (c.only hf hb hi hp).2.2
  refine ⟨B,c.distinct,hp.2,fun x hx => c.full x ((hh x).mp hx),?_,?_,hB.1,htr⟩
  · intro w hn q hq he
    exact hn (c.only hf hb hi (q:=q) ⟨hq,he⟩).2.1
  · intro i v
    rw [based_tangent]
    exact hB.2 i v

theorem correct_near (c : Crossing F t y p) (hf : Regular F) {P : Tilt → Prop}
    (hp : ∀ᶠ b in 𝓝 0, P b) : ∃ b, P b ∧ Safe F b ∧ Corrected F (tilted F b) := by
  obtain ⟨b,A,hb,hs,ha,hd⟩ := c.tilt hf hp
  obtain ⟨B,hB⟩ := c.ordinary hf hs ha hd
  have he := c.single hf hs
  refine ⟨b,hb,hs,hs.regular hf,hs.tilted_off (by simp),hs.tilted_off (by simp),
    ?_,by rw [he,ncard_singleton],fun x hx s => hx (oldTime F b x s),
    fun s x => ⟨oldTime F b x s,rfl⟩⟩
  intro r hr
  rw [he,mem_singleton_iff] at hr
  rw [hr]
  exact ⟨y,p,B,hB⟩

theorem correct (c : Crossing F t y p) (hf : Regular F) : ∃ G : Movie, Corrected F G := by
  obtain ⟨b,_,_,h⟩ := c.correct_near hf (P:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨tilted F b,h⟩

theorem reciprocal (c : Crossing F t y p) (hf : Regular F)
    (hu : IsOpen u) (hi : ∀ s a, F s a ∈ u) (hx : At u (F 0) x) (hz : At u (F 1) z) :
    Reciprocal u x z := by
  obtain ⟨G,hG,h₀,h₁,ht,hn,_,hs⟩ := c.correct hf
  have hI (r : ℝ) (a : S) : G r a ∈ u := by
    obtain ⟨s,he⟩ := hs r a
    rw [he]
    exact hi _ _
  have h := placement_chain hG hu hI zero_le_one ht
    (show At u (G 0) x from h₀.symm ▸ hx) (show At u (G 1) z from h₁.symm ▸ hz)
  rw [hn] at h
  cases h with
  | step h e => cases h; exact e

end Crossing
end SphereQ.MarkedTime
end
#print axioms SphereQ.MarkedTime.Crossing.correct
#print axioms SphereQ.MarkedTime.Crossing.reciprocal
