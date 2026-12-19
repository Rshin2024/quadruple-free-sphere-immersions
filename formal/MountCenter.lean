import MountAir
import EventChamber

/-!
# The actual insertion centre in the exterior octant

At positive comparison time the inverse normal form sends the marked
diagonal centre to the exterior of each of the four participating
spheres. The fifth sign agrees with the sign at the crossing. These
statements refer to the centre of the actual outgoing replacement.
-/

noncomputable section
namespace Mount
open Filter Topology Set MarkedDisks
open TestSpheres (Pt Param z orientation Ready AuxiliaryChart Scale crossing crossingPt
  nearAxis priorFour priorFive)
open ChartMovie.Crossing (World SameSide IsSign axis)
open scoped ContDiff

variable {n : ℕ} {g : Fin n → Fin 5} {b : Fin n → Bool} {l : Fin 4 → Fin n}
  {k : Fin 4} {γ : ℝ → Param} {X : Pt} {r : ℝ}
  (M : AuxiliaryChart g b l k γ X)

def centreTime (L : ℝ) : World := (SphereQ.window L,pole L)
def inverseAt (L : ℝ) : World := (SphereQ.window L,M.ψ (centreTime L))
def atCenter (L : ℝ) := X + M.ψ (centreTime L)

theorem inverse_origin : M.ψ 0 = 0 := by
  have h := M.ambient.left 0 0
  rw [Prod.mk_zero_zero,M.normal.zero,Prod.mk_zero_zero] at h
  exact h

theorem inverseAt_tends : Tendsto (inverseAt M) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : Continuous (inverseAt M) := by
    have hm := M.ambient.inv_smooth.continuous
    unfold inverseAt centreTime SphereQ.window pole
    fun_prop
  have hz : inverseAt M 0 = 0 := by
    simp [inverseAt,centreTime,SphereQ.window,pole,Prod.mk_zero_zero,inverse_origin]
  simpa only [hz] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem center_tends : Tendsto (atCenter M) (𝓝[>] (0:ℝ)) (𝓝 X) := by
  have ht := (tendsto_const_nhds (x := X)).add (inverseAt_tends M).snd_nhds
  rw [Prod.snd_zero,add_zero] at ht
  exact ht

theorem center_air (hx : nearAxis X) (hu : X.2.2 < 3000) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), air (atCenter M L) := by
  have ht := center_tends M
  filter_upwards [ht.fst_nhds.abs.eventually (eventually_lt_nhds hx.1.1),
    ht.snd_nhds.fst_nhds.abs.eventually (eventually_lt_nhds hx.1.2),
    ht.snd_nhds.snd_nhds.eventually (eventually_gt_nhds hx.2),
    ht.snd_nhds.snd_nhds.eventually (eventually_lt_nhds hu)] with L h1 h2 h3 h4
  exact ⟨⟨⟨h1,h2⟩,h3⟩,h4.le⟩

private theorem same_positive {s v w : ℝ} (hs : IsSign s) (he : SameSide (s*v) (s*w))
    (hv : 0 < v) : 0 < w := by
  have hh := (he.scale s).pos
  rw [← mul_assoc,hs.sq,one_mul,← mul_assoc,hs.sq,one_mul] at hh
  exact hh.mp hv

theorem center_exterior :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ j,
      0 < TestSpheres.residual (γ (SphereQ.window L)) (atCenter M L) (z (g (l j))) := by
  filter_upwards [self_mem_nhdsWithin,(inverseAt_tends M).eventually M.normal.planes]
    with L hL he
  change 0 < L at hL
  have hit : M.χ (inverseAt M L) = pole L := M.ambient.right _ _
  have hh := ChartMovie.Crossing.diagonal_bounds M.signing hL
    (X := pole L) (by rw [sub_self]; simp [normSq]; positivity)
  have htop : MarkedLabels.height M.a (pole L) < SphereQ.window L := by
    unfold SphereQ.window
    have hr : (1:ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [hh.2.1]
  intro j
  obtain ⟨v,rfl⟩ := (TestSpheres.reorder k).surjective j
  obtain ⟨w,rfl⟩ := M.q.surjective v
  refine Fin.lastCases ?_ (fun i => ?_) w
  · have hs := he.2
    rw [hit] at hs
    simp only [Function.comp_apply,M.order.last,TestSpheres.eventLevels,TestSpheres.levels,
      TestSpheres.faceSigns,TestSpheres.eventOrder,TestSpheres.reorder_last,zero_add] at hs
    change 0 < TestSpheres.residual (γ (SphereQ.window L)) (atCenter M L)
      (z (g (l (TestSpheres.reorder k (M.q 3)))))
    rw [M.order.last,TestSpheres.reorder_last]
    exact same_positive (TestSpheres.orientation_sign _) hs (sub_pos.mpr htop)
  · have hs := he.1 i
    rw [hit] at hs
    simp only [Function.comp_apply,M.order.first,TestSpheres.eventLevels,TestSpheres.levels,
      TestSpheres.retainedSigns,TestSpheres.faceSigns,TestSpheres.eventOrder,zero_add] at hs
    rw [M.order.first]
    exact same_positive (TestSpheres.orientation_sign _) hs (hh.1 i)

theorem five_center_air {s : Bool} {i : Fin 5} {b : Signs} (h : Scale r)
    (M : Window.FiveChart r s i b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), air (atCenter M L) := by
  have hp := h.crossing_ready s i
  have hc := hp.chart i k
  have he : TestSpheres.nearPoint (TestSpheres.labels i) k (crossing r s i) =
      crossingPt r s i := hc.near_curve rfl
  have hx := hc.close
  rw [he] at hx
  have hq := (TestSpheres.crossing_quadruple r s i _).mpr rfl 0
  have hz : (crossingPt r s i).2.2 < 200 := by
    by_contra! hn
    exact (TestSpheres.outside_box (abs_lt.mp hp.small_u).2.le hp.small_v.le
      (.inr (.inl hn)) (i.succAbove 0)).ne' hq
  exact center_air M hx (by linarith)

theorem fifth_center_sign {s : Bool} {i : Fin 5} {b : Signs} (h : Scale r)
    (M : Window.FiveChart r s i b k) :
    ∀ᶠ L in 𝓝[>] (0:ℝ),
      let d := TestSpheres.residual (priorFive r s i (SphereQ.window L)) (atCenter M L) (z i)
      (0 < d ↔ 0 < TestSpheres.fifthResidual r s i) ∧
      (d < 0 ↔ TestSpheres.fifthResidual r s i < 0) := by
  have hc : Continuous SphereQ.window := by unfold SphereQ.window; fun_prop
  have h0 : Tendsto SphereQ.window (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [SphereQ.window] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he := (TestSpheres.priorFive_smooth r s i).continuous.tendsto 0
  rw [h.priorFive_zero] at he
  have hr : Continuous (fun a : Param × Pt => TestSpheres.residual a.1 a.2 (z i)) := by
    unfold TestSpheres.residual TestSpheres.sq
    fun_prop
  have ht := (hr.tendsto _).comp ((he.comp h0).prodMk_nhds (center_tends M))
  rcases (TestSpheres.fifth_ne h.pos s i).lt_or_gt with hn|hp
  · filter_upwards [ht.eventually (eventually_lt_nhds hn)] with L hl
    exact ⟨iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hn.le),iff_of_true hl hn⟩
  · filter_upwards [ht.eventually (eventually_gt_nhds hp)] with L hl
    exact ⟨iff_of_true hl hp,iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hp.le)⟩

end Mount
