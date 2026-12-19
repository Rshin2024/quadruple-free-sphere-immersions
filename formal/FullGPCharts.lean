import FullGPData

/-!
# Independence of charts and of the time coordinate

The linear traces are transverse exactly when their translates
have a common point for every choice of translation vectors. This
criterion is invariant under one invertible change of spacetime
coordinates applied to all sheets.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {F : Movie} {n : ℕ} {t : ℝ} {x c : S}

theorem tangent_range (hf : Regular F) (c : S) (t : ℝ) (q : P) :
    (tangent F t (param c q)).toLinearMap.range =
      (fderiv ℝ (traceIn F c) (t,q)).toLinearMap.range := by
  have hq : q ∈ (chartAt P c).target := (param_target c).symm ▸ mem_univ _
  have hx := (chartAt P c).map_target hq
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    have hh := trace_change hf.1 hx t v
    rw [(chartAt P c).right_inv hq] at hh
    exact hh
  · rw [LinearMap.finrank_range_of_inj (f:=(tangent F t (param c q)).toLinearMap)
      (tangent_injective hf _ _)]
    exact LinearMap.finrank_range_le _

theorem transverse_of_rank (hf : Regular F) {c : Fin n → S} {z : Data n}
    (h : Surjective (fderiv ℝ (system F c) z)) :
    Transverse F z.1 (points c z) := by
  intro a
  let L := fun i => fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i)
  let b := fun i => L i ((a i).1,0)
  obtain ⟨u,hu⟩ := h (fun i => (a i).2 - (b i).2)
  refine ⟨(u.1,u.2.2),fun i => ?_⟩
  change _ ∈ (tangent F z.1 (param (c i) (z.2.1 i))).toLinearMap.range
  rw [tangent_range hf]
  have hs : (L i (u.1,u.2.1 i)).2 - u.2.2 = (a i).2 - (b i).2 :=
    (system_derivative hf.1 c z u i).symm.trans (congrFun hu i)
  refine ⟨(u.1,u.2.1 i) + ((a i).1,0),?_⟩
  change L i _ = _
  rw [map_add]
  apply Prod.ext
  · exact congrArg₂ (· + ·) (trace_time hf.1 _ _ _) (trace_time hf.1 _ _ _)
  · change (L i (u.1,u.2.1 i)).2 + (b i).2 = u.2.2 + (a i).2
    rw [sub_eq_sub_iff_add_eq_add.mp hs,add_comm]

theorem rank_of_transverse (hf : Regular F) {c : Fin n → S} {z : Data n}
    (h : Transverse F z.1 (points c z)) :
    Surjective (fderiv ℝ (system F c) z) := by
  intro a
  obtain ⟨w,hw⟩ := h (fun i => (0,a i))
  have hc (i) : ∃ v, fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i) v = w + (0,a i) := by
    change _ ∈ (fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i)).toLinearMap.range
    rw [← tangent_range hf]
    exact hw i
  choose v hv using hc
  refine ⟨(w.1,fun i => (v i).2,w.2),?_⟩
  funext i
  have ht : (v i).1 = w.1 := (trace_time hf.1 _ _ _).symm.trans
    ((congrArg Prod.fst (hv i)).trans (add_zero _))
  rw [system_derivative hf.1]
  change (fderiv ℝ (traceIn F (c i)) (z.1,z.2.1 i) (w.1,(v i).2)).2 - w.2 = _
  rw [← ht,Prod.mk.eta,hv,Prod.snd_add,add_sub_cancel_left]

theorem meets_of_system {c : Fin n → S} {z : Data n}
    (hp : Injective (points c z)) (he : system F c z = 0) :
    Meets (F z.1) (points c z) z.2.2 :=
  ⟨hp,fun i => sub_eq_zero.mp (congrFun he i)⟩

theorem system_of_meets {p : Fin n → S} {y : Y}
    (hp : Meets (F t) p y) {c : Fin n → S} (hc : ∀ i, p i ∈ (chartAt P (c i)).source) :
    points c (t,coords c p,y) = p ∧ system F c (t,coords c p,y) = 0 := by
  have h : points c (t,coords c p,y) = p :=
    funext fun i => (chartAt P _).left_inv (hc i)
  refine ⟨h,?_⟩
  funext i
  change F t (points c (t,coords c p,y) i) - y = 0
  rw [h,hp.2,sub_self]

theorem transverse_at (hf : Regular F) (hr : RegularSystems F n)
    (ht : t ∈ OpenI) {p : Fin n → S} {y : Y} (hp : Meets (F t) p y) :
    Transverse F t p := by
  obtain ⟨c,hc,_,hi⟩ := system_at hr ht hp.1 hp.2
  have hh := transverse_of_rank hf hi
  rw [(system_of_meets hp hc).1] at hh
  exact hh

theorem interior_of_systems (hf : Regular F) (h : RegularSystems F n) : Interior F n :=
  fun _ _ ht hp he => rank_of_transverse hf (transverse_at hf h ht (meets_of_system hp he))

theorem Interior.systems (h : Interior F n) : RegularSystems F n := fun _ => h _

theorem Transverse.tilt {p : Fin n → S} (h : Transverse F t p)
    (hf : Regular F) {b : Tilt} (hb : Safe F b) {y : Y} (hp : Meets (F t) p y)
    (hn : 0 < n) :
    Transverse (tilted F b) (clock b (t,y)) p := by
  let L := fderiv ℝ (warp b) (t,y)
  have hi : Injective L := by
    have he := hb.warp_rank t (p ⟨0,hn⟩)
    rwa [hp.2] at he
  have hs : Surjective L := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hi
  intro a
  choose v hv using fun i => hs (a i)
  obtain ⟨w,hw⟩ := h v
  refine ⟨L w,fun i => ?_⟩
  obtain ⟨q,hq⟩ := hw i
  have he := hb.trace_derivative hf.1 t (p i) q
  unfold track at he
  rw [hp.2,hq,map_add] at he
  exact ⟨_,he.trans (congrArg (L w + ·) (hv i))⟩

theorem original (hf : Regular F) {b : Tilt} (hb : Safe F b)
    {s : ℝ} (hs : s ∈ OpenI) {p : Fin n → S} {y : Y}
    (hp : Meets (tilted F b s) p y) (hn : 0 < n) :
    ∃ t ∈ OpenI, clock b (t,y) = s ∧ Meets (F t) p y := by
  let t := oldTime F b (p ⟨0,hn⟩) s
  have hv (i) : vertical b y (oldTime F b (p i) s) = s := by
    rw [← hp.2 i]
    exact hb.right hf.1 _ _
  have he : vertical b y t = s := hv ⟨0,hn⟩
  have ht : t ∈ Icc (0:ℝ) 1 := hb.old_mem hf.1 _ (Ioo_subset_Icc_self hs)
  have hy : y ∈ swept F := (show F t (p ⟨0,hn⟩) = y from hp.2 _) ▸ swept_mem F ht _
  refine ⟨t,?_,he,hp.1,fun i => ?_⟩
  · by_contra hm
    have ht' := (clock_off b y hm).symm.trans he
    exact hm (ht'.symm ▸ hs)
  · have ht' := (hb.vertical_mono y hy).injective ((hv i).trans he.symm)
    exact (congrArg (fun r => F r (p i)) ht'.symm).trans (hp.2 i)

theorem tilt_interior (hf : Regular F) {b : Tilt} (hb : Safe F b)
    (hr : RegularSystems F n) (hn : 0 < n) : Interior (tilted F b) n := by
  intro c z ht hi he
  obtain ⟨t,ht',he',hp⟩ := original hf hb ht (meets_of_system hi he) hn
  apply rank_of_transverse (hb.regular hf)
  rw [← he']
  exact (transverse_at hf hr ht' hp).tilt hf hb hp hn

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.tilt_interior
