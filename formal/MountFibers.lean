import MountAssembly

/-!
# Exact event accounting before shrinking the box

Away from the region containing the actual sphere intersections, a
fibre can have at most one old wall point, one point on a thin attachment
and one point of a spherical part. Elsewhere each label has exactly
the fibre prescribed by its polynomial equation.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks
open WallSwitch (wall)
open TestSpheres (Pt Param z residual radiusSq tube fourDistinct)
open scoped ContDiff

def live (q : Param) (R s : Values) (i : Fin 5) :=
  s i = 1 ∧ R i ^ 2 = radiusSq q (z i)

def meets (q : Param) (R s : Values) (X : Pt) (i : Fin 5) :=
  live q R s i ∧ residual q X (z i) = 0

def fourEvent (q : Param) (R s : Values) (X : Pt) :=
  ∃ a : Fin 4 → Fin 5, Function.Injective a ∧ ∀ k, meets q R s X (a k)

variable {q : Param} {R s : Values} {u v : Plane} {X Y : Pt} {b : Signs} {i : Fin 5}

theorem Config.main_of_event (h : Config q R s) (he : fourEvent q R s X) : Main X := by
  obtain ⟨a,ha,hm⟩ := he
  exact common_main h.u h.v (ha.ne (show (0:Fin 4) ≠ 1 by decide)) (hm 0).2 (hm 1).2

theorem Config.site_image (h : Config q R s) (ht : tag u = some i)
    (he : assembly R s b u = box X) :
    meets q R s X i ∨ tube i X := by
  have hp := tag_some.mp ht
  rw [assembly_site _ _ _ hp] at he
  have hi := h.shapes i
  rcases hi.state with ha|ha
  · have hs := hi.image (b i) (le_of_lt hp)
    rw [he,unbox_box] at hs
    exact hs.imp_left (fun hh => ⟨ha,hh⟩)
  · have hs := short_tube i (b i) hi.weight (le_of_lt hp)
    rw [← ha,he,unbox_box] at hs
    exact .inr hs

theorem Config.locate (h : Config q R s) (hm : Main X) (he : assembly R s b u = box X) :
    ∃ i, tag u = some i ∧ meets q R s X i := by
  cases ht : tag u with
  | none =>
    rw [assembly_old _ _ _ ht] at he
    have hz : 0 = X.2.2 + 2000 := congrArg Prod.fst he
    linarith [hm.2]
  | some i =>
    refine ⟨i,rfl,(h.site_image ht he).resolve_right ?_⟩
    exact fun hh => hm.1 (TestSpheres.tube_lower hh)

theorem Config.realize (h : Config q R s) (hm : Main X) (b : Signs) (he : meets q R s X i) :
    ∃ u : Plane, tag u = some i ∧ ‖u‖ ≤ 40 ∧ assembly R s b u = box X := by
  obtain ⟨⟨hs,hr⟩,hx⟩ := he
  obtain ⟨p,hp,hq⟩ := arm_onto (b i) (h.shapes i).radius hr hm hx
  have ht := tag_foot i (show ‖p‖ < 4 by linarith)
  exact ⟨foot i p,ht,site_bound (tag_some.mp ht),by rw [assembly_foot _ _ _ i (by linarith),hs,hq]⟩

theorem Config.unique_fibre (h : Config q R s) (hm : Main X) (b : Signs) :
    meets q R s X i ↔ ∃! u, tag u = some i ∧ assembly R s b u = box X := by
  constructor
  · intro he
    obtain ⟨u,hu,_,hx⟩ := h.realize hm b he
    exact ⟨u,⟨hu,hx⟩,fun _ hv => h.valid.same_tag
      (hv.2.trans hx.symm) (hv.1.trans hu.symm)⟩
  · rintro ⟨u,⟨hu,hx⟩,_⟩
    exact (h.site_image hu hx).resolve_right fun hh => hm.1 (TestSpheres.tube_lower hh)

private def group (X : Pt) (u : Plane) : Fin 3 := by
  classical
  exact match tag u with
    | none => 0
    | some i => if tube i X then 1 else 2

private theorem same_group (h : Config q R s) (hm : ¬Main X)
    (hu : assembly R s b u = box X) (hv : assembly R s b v = box X)
    (he : group X u = group X v) : u = v := by
  classical
  apply h.valid.same_tag (hu.trans hv.symm)
  cases hi : tag u <;> cases hj : tag v
  · rfl
  · simp only [group,hi,hj] at he
    split at he <;> contradiction
  · simp only [group,hi,hj] at he
    split at he <;> contradiction
  rename_i i j
  simp only [group,hi,hj] at he
  by_cases ht : tube i X
  · rw [if_pos ht] at he
    have hw : tube j X := by
      by_contra hn
      rw [if_neg hn] at he
      contradiction
    rw [TestSpheres.tubes_disjoint ht hw]
  · rw [if_neg ht] at he
    have hw : ¬tube j X := by
      intro hw
      rw [if_pos hw] at he
      contradiction
    have ha := ((h.site_image hi hu).resolve_right ht).2
    have hb := ((h.site_image hj hv).resolve_right hw).2
    exact congrArg some (by_contradiction fun hn => hm (common_main h.u h.v hn ha hb))

theorem Config.four_iff (h : Config q R s) (b : Signs) (X : Pt) :
    fourDistinct (assembly R s b) (box X) ↔ fourEvent q R s X := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hm : Main X := by
      by_contra hn
      have hin : Function.Injective (fun k => group X (p k)) :=
        fun k l hh => hp (same_group h hn (he k) (he l) hh)
      have hc := Fintype.card_le_of_injective _ hin
      simp at hc
    choose a ha hh using fun k => h.locate hm (he k)
    refine ⟨a,fun k l hkl => hp (h.valid.same_tag ((he k).trans (he l).symm) ?_),hh⟩
    rw [ha,ha,hkl]
  · intro he
    have hm := h.main_of_event he
    obtain ⟨a,ha,hx⟩ := he
    choose p ht _ hp using fun k => h.realize hm b (hx k)
    refine ⟨p,fun k l hkl => ha (Option.some.inj ?_),hp⟩
    rw [← ht,← ht,hkl]

theorem cubic_free (hv : q.2 = 0) (hu : q.1 < 0)
    (X : Pt) : ¬fourEvent q R s X := by
  rintro ⟨a,ha,hm⟩
  have he := TestSpheres.cubic_no_quadruple (TestSpheres.z_strict.injective.comp ha) hu.ne X
  apply he
  rw [← hv]
  exact fun k => (hm k).2

end Mount
