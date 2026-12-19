import ConvertMount

/-!
# The side of every participating sphere along its return axis

In the chart we use the unsigned exterior residual of each mounted
sphere. Cancelling the common coorientation sign identifies this residual
with the positive coordinate side or the incoming side of the fourth
plane. Each axis is on that side immediately before its foot.
-/

noncomputable section
open Set Filter Function ChartMovie MarkedDisks
open ChartMovie.Crossing (World SameSide IsSign axis model_first model_fourth ModelPlane)
open TestSpheres (AuxiliaryChart Param Ready eventOrder orientation residual z)
open scoped ContDiff Topology
namespace SphereQ.Convert
open Tubes (J Placement)
open Mount (Window Index study atCenter)

def exterior (a : Fin 3 → ℝ) (L : ℝ) (i : J) (X : Y) :=
  splitFour (fun j => axis j X) (window L - MarkedLabels.height a X) i

theorem exterior_old {a : Fin 3 → ℝ} (ha : signOK a) (L : ℝ) (i : J) (p : P) :
    exterior a L i (old a L i p) = 0 := by
  have h (j : J) : ModelPlane a L 2 (old a L j p) j := ⟨mark _ j p,label_mark _ j p,rfl⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change exterior a L 3 (old a L 3 p) = 0
    have he := (model_fourth ha _ _ _).mp (h 3)
    rw [exterior,split_last,he,right_clock,sub_self]
  · rw [exterior,split_first]
    exact (model_first _ _ _ _ _).mp (h j.castSucc)

theorem exterior_near_stop {a : Fin 3 → ℝ} (ha : signOK a) {L : ℝ} (hL : 0 < L)
    (i : J) : ∀ᶠ q in 𝓝[<] (stop L i), 0 < exterior a L i (core a L i q) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ∀ᶠ q in 𝓝[<] (stop L 3), 0 < exterior a L 3 (core a L 3 q)
    rw [stop,split_last]
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (by linarith : 6*L < 20*L))] with q hq hq'
    have he : core a L 3 q = FourDisk.coords (flatChart a (0,q)) := by
      rw [core,solid_last]
      change coordMap (MarkedBend.improved a L 1 (MarkedBendBridge.Shorten.move L L q) +
        MarkedFrame.frame a L 1 (MarkedBendBridge.Shorten.move L L q) 0) = _
      rw [MarkedBendBridge.Shorten.move_last hL (by linarith : 23*L/8 ≤ q),
        MarkedFrame.outer_fixed ha hL hq'.le]
      rfl
    have hm : MarkedLabels.height a (core a L 3 q) = q * Real.sqrt 3 :=
      (flat_height ha q).mpr ⟨0,he.symm⟩
    rw [exterior,split_last,hm,window]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (show q < 20*L from hq) (by positivity))
  · rw [stop,split_first]
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [exterior,split_first,core_first]
    fin_cases j <;> exact sub_pos.mpr hq

theorem cancel_sign {s v w : ℝ} (hs : IsSign s) (he : SameSide (s*v) (s*w)) :
    SameSide v w := by
  have hh := he.scale s
  rwa [← mul_assoc,hs.sq,one_mul,← mul_assoc,hs.sq,one_mul] at hh

variable {f : Map} {x : S} {u : U} {n : ℕ} {g : Fin n → Fin 5}
    {l : Fin 4 → Fin n} {k : Fin 4} {b : Mount.Signs} {γ : ℝ → Param} {X : Y}
    (W : Window f x u) (M : AuxiliaryChart g (b ∘ g) l k γ X)

def score (L : ℝ) (i : J) (Y : SphereQ.Y) :=
  residual (γ (window L)) (W.localPoint Y) (z (orderedLabel M i))

theorem score_smooth (L : ℝ) (i : J) : ContDiff ℝ ∞ (score W M L i) := by
  have h : ContDiff ℝ ∞ (fun Y => residual (γ (window L)) Y (z (orderedLabel M i))) := by
    unfold TestSpheres.residual TestSpheres.sq
    fun_prop
  exact h.comp W.local_chart.smooth

theorem chart_residual {w : World}
    (h : Crossing.Equations (fun w => TestSpheres.eventLevels g (b ∘ g) l k γ X w ∘ M.q)
      M.χ (TestSpheres.retainedSigns (TestSpheres.faceSigns (b ∘ g) l k) ∘ M.p)
      M.a (orientation ((b ∘ g) (l k))) w)
    (i : J) {L : ℝ} {Y : SphereQ.Y} (ht : w.1 = window L) (he : M.χ w = Y) :
    SameSide (exterior M.a L i Y) (residual (γ (window L)) (X+w.2) (z (orderedLabel M i))) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hs := h.2
    rw [he,ht] at hs
    simp only [comp_apply,M.order.last,TestSpheres.eventLevels,TestSpheres.levels,
      TestSpheres.faceSigns,TestSpheres.eventOrder,TestSpheres.reorder_last,zero_add,ht] at hs
    change SameSide (exterior _ _ 3 _) (residual _ _ (z (orderedLabel M 3)))
    rw [exterior,split_last,orderedLabel,M.order.last]
    simp only [TestSpheres.eventOrder,comp_apply,TestSpheres.reorder_last]
    exact cancel_sign (TestSpheres.orientation_sign _) hs
  · have hs := h.1 j
    rw [he] at hs
    simp only [comp_apply,M.order.first,TestSpheres.eventLevels,TestSpheres.levels,
      TestSpheres.retainedSigns,TestSpheres.faceSigns,zero_add,ht] at hs
    rw [exterior,split_first,orderedLabel,M.order.first]
    exact cancel_sign (TestSpheres.orientation_sign _) hs


structure Exposed (L : ℝ) : Prop where
  study : ∀ Z, normSq Z ≤ (60*L)^2 → Mount.study (X + M.ψ (window L,Z))
  sides : ∀ Z, normSq Z ≤ (60*L)^2 → ∀ i : J, SameSide (exterior M.a L i Z)
    (score W M L i ((mountedChart W M L).toWorld Z))

theorem exposed (hx : study X) : ∀ᶠ L in 𝓝[>] (0 : ℝ), Exposed W M L := by
  have h₀ : M.ψ 0 = 0 := Mount.inverse_origin M
  have ht : Tendsto (Crossing.liftSpace M.ψ) (𝓝 0) (𝓝 0) := by
    have hs : Continuous (Crossing.liftSpace M.ψ) :=
      continuous_fst.prodMk M.ambient.inv_smooth.continuous
    have hz : Crossing.liftSpace M.ψ 0 = 0 := Prod.ext rfl h₀
    simpa only [hz] using hs.tendsto 0
  have hh : ∀ᶠ w : World in 𝓝 0, study (X + w.2) := by
    have ht' : Tendsto (fun w : World => X+w.2) (𝓝 0) (𝓝 X) := by
      simpa [Pi.add_def] using
        ((continuous_const (y := X)).add (continuous_snd (X := ℝ))).tendsto (0 : World)
    exact ht'.eventually (Mount.study_open.eventually_mem hx)
  filter_upwards [Crossing.cylinder (ht.eventually (hh.and M.normal.planes))] with L h
  have hm := h 2
  rw [right_clock] at hm
  refine ⟨fun Z hZ => (hm Z hZ).1,?_⟩
  intro Z hZ i
  have hd := chart_residual M (hm Z hZ).2 i (L := L) rfl (M.ambient.right _ _)
  change SameSide _ (residual _ (W.localPoint (W.world (X + M.ψ (window L,Z)))) _)
  rw [W.local_world]
  exact hd

variable {L : ℝ} {α : Placement}

theorem Exposed.zero (h : Exposed W M L) (hL : 0 < L) (i : J) (p : P) (hp : ‖p‖ ≤ L) :
    score W M L i ((mountedChart W M L).toWorld (old M.a L i p)) = 0 :=
  (h.sides _ (old_bound M.signing hL _ (hp.trans (by linarith))) i).eq_zero.mp
    (exterior_old M.signing _ _ _)

theorem Exposed.incoming (h : Exposed W M L) (hL : 0 < L) (α : Placement) (i : J) :
    ∀ᶠ s in 𝓝[<] ((mountedKit W M L α).stop i),
      0 < score W M L i ((mountedKit W M L α).tube i (s,0)) := by
  have hstop := hL.trans_le (stop_long hL i)
  change ∀ᶠ s in 𝓝[<] (stop L i),
    0 < score W M L i ((mountedChart W M L).toWorld (core M.a L i s))
  filter_upwards [exterior_near_stop M.signing hL i,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hstop)] with s hs hq hp
  have hm := core_bounds M.signing hL i (show s ∈ Ioc (0 : ℝ) (stop L i) from
    ⟨hp,(show s < stop L i from hq).le⟩)
  exact (h.sides _ (hm.2.trans (by nlinarith [sq_nonneg L])) i).pos.mp hs

end SphereQ.Convert
end
#print axioms SphereQ.Convert.exposed
#print axioms SphereQ.Convert.Exposed.incoming
