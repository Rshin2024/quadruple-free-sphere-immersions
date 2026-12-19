import FullGPCharts

/-! # Full rank and uniqueness at an ordinary quadruple time -/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {F : Movie} {t : ℝ} {p q : Fin 4 → S} {y z : Y}
  {A : World →L[ℝ] Levels}

theorem common_zero (ho : Ordinary F t y p A) (hq : Coincidence (F t) q z)
    {w : World} (hw : ∀ i, ∃ v, tangent F t (q i) v = w) : w = 0 := by
  apply ho.independent
  rw [map_zero]
  funext i
  obtain ⟨j,hj⟩ := (show p i ∈ range q from
    (Parity.same_preimages ho hq).2.symm ▸ mem_range_self i)
  obtain ⟨v,hv⟩ := hw j
  rw [hj] at hv
  have h := ho.normal i v
  rwa [based_tangent,hv] at h

theorem centered_rank (hf : Regular F) (ho : Ordinary F t y p A)
    (hq : Coincidence (F t) q z) :
    Injective (fderiv ℝ (system F q) (t,0,z)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hi (i) : tangent F t (q i) (v.1,v.2.1 i) = (v.1,v.2.2) := by
    apply Prod.ext (trace_time hf.1 _ _ _)
    have hh := congrFun hv i
    rw [system_derivative hf.1] at hh
    exact sub_eq_zero.mp hh
  have hz : (v.1,v.2.2) = (0:World) := common_zero ho hq fun i => ⟨_,hi i⟩
  refine Prod.ext (congrArg (fun w : World => w.1) hz) (Prod.ext ?_ (congrArg (fun w : World => w.2) hz))
  funext i
  exact congrArg Prod.snd (tangent_injective hf t (q i)
    ((hi i).trans (hz.trans (map_zero _).symm)))

theorem four_interior (hf : Regular F) (ht : TransverseOn F 0 1) :
    Interior F 4 := by
  intro c w hw hp he
  let p := points c w
  have hm : Coincidence (F w.1) p w.2.2 := meets_of_system hp he
  obtain ⟨y,q,A,ho⟩ := ht w.1 ⟨Ioo_subset_Icc_self hw,fun h => h _ _ hm⟩
  have hi := centered_rank hf ho hm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank four_dim
    (f:=(fderiv ℝ (system F p) (w.1,0,w.2.2)).toLinearMap)).mp hi
  have htr := transverse_of_rank hf (c:=p) (z:=(w.1,0,w.2.2)) hs
  have hh : points p (w.1,0,w.2.2) = p := funext fun _ => at_center _
  rw [hh] at htr
  exact rank_of_transverse hf htr

theorem no_five_of_ordinary (ht : TransverseOn F 0 1) : NoFive F := by
  intro s hs w r hr
  let p := fun i : Fin 4 => r i.castSucc
  have hp : Coincidence (F s) p w :=
    ⟨hr.1.comp (Fin.castSucc_injective _),fun i => hr.2 _⟩
  obtain ⟨y,q,A,ho⟩ := ht s ⟨hs,fun h => h _ _ hp⟩
  obtain ⟨hy,hp'⟩ := Parity.same_preimages ho hp
  obtain ⟨j,hj⟩ := ho.full _ ((hr.2 (Fin.last 4)).trans hy)
  obtain ⟨i,hi⟩ := (show q j ∈ range p by rw [hp'];exact mem_range_self _)
  exact (Fin.castSucc_ne_last i) (hr.1 (hi.trans hj.symm))

theorem restrict_time (hf : Free (F 0)) (hg : Free (F 1)) (ht : t ∈ times F 0 1) :
    t ∈ OpenI := by
  refine ⟨ht.1.1.lt_of_ne ?_,ht.1.2.lt_of_ne ?_⟩
  · intro h
    exact ht.2 (h ▸ hf)
  · intro h
    exact ht.2 (h.symm ▸ hg)

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.four_interior
#print axioms SphereQ.FullGP.no_five_of_ordinary
