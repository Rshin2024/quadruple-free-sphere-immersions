import RelativeAssign

/-!
# The fourth image is stationary during the cyclic turn

The deformation only reaches the part of the fourth disk with a
straight diagonal axis. Its axial coordinate and transverse norm
are invariants, so a point of that disk moves within the same
source-radius circle.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks MarkedProfile
open MarkedBendBridge MarkedBend
open ChartMovie (signOK widthOK coordMap)
open scoped ContDiff Topology Real RealInnerProductSpace
namespace SphereQ.Relative.Cycle
open Model (bubble bubble_outer)

variable {L η : ℝ} {a : Fin 3 → ℝ} {p : Plane} {x : Pt}

theorem active_axis (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hx : normSq (bubble a L η p - pole L) < (5*L/12)^2) :
    ‖p‖ ≤ L ∧ MarkedRound.position L L η p < 4*L := by
  let F := MarkedFrame.frame a L 1
  let t := MarkedRound.position L L η p
  let n := MarkedRound.offset F L L η p
  have hu : ‖finalFourth a L η p - originAt L‖ < 5*L/12 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      ((FourDisk.sq_formula (finalFourth a L η p - originAt L)).symm.trans_lt hx)
  have hb := norm_le_norm_sub_add (finalFourth a L η p) (originAt L)
  rw [origin_norm hL.le] at hb
  have h₀ : ‖finalFourth a L η p‖ < 3*L := by linarith [station_bound hL le_rfl]
  have hp : ‖p‖ ≤ L := by
    by_contra! hm
    have hs : normSq (bubble a L η p) < (3*L)^2 :=
      (FourDisk.sq_formula _).trans_lt ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr h₀)
    rw [bubble_outer ha hL he hm.le,flat_sq ha] at hs
    linarith [sq_nonneg ‖p‖,sq_pos_of_pos hL]
  have hs : Section L L η t ‖n‖ := MarkedRound.actual_section hL he ⟨hL.le,le_rfl⟩ F
    ⟨p,mem_closedBall_zero_iff.mpr hp⟩
  have hd := norm_sub_le (improved a L 1 t + n) n
  rw [add_sub_cancel_right,EntireStem.raynorm ha] at hd
  change ‖improved a L 1 t + n‖ < 3*L at h₀
  refine ⟨hp,?_⟩
  change t < 4*L
  linarith [le_abs_self t,(Section.limits he ⟨hL.le,le_rfl⟩ hs).2.2.1]

theorem fixed_coordinates (a : Fin 3 → ℝ) (L s : ℝ) (X : E) :
    let Z := toSpace (move L s (coordMap X))
    ‖Z - originAt L‖^2 = ‖X - originAt L‖^2 ∧
      ⟪Z - originAt L,dir a 1⟫ = ⟪X - originAt L,dir a 1⟫ := by
  dsimp only
  constructor
  · rw [← FourDisk.sq_formula,← FourDisk.sq_formula (X - originAt L)]
    exact move_radius L s (coordMap X)
  rw [final_projection,final_projection]
  exact congrArg (fun v => v / Real.sqrt 3) (move_axial L s (coordMap X))

theorem move_normal (hL : 0 < L) {t : ℝ} (ht : t < 4*L) {n Z : E}
    (hn : ⟪n,deriv (improved a L 1) t⟫ = 0)
    (hr : ‖Z - originAt L‖^2 = ‖improved a L 1 t + n - originAt L‖^2)
    (hz : ⟪Z - originAt L,dir a 1⟫ = ⟪improved a L 1 t + n - originAt L,dir a 1⟫) :
    ‖Z - improved a L 1 t‖^2 = ‖n‖^2 ∧
      ⟪Z - improved a L 1 t,deriv (improved a L 1) t⟫ = 0 := by
  let X := improved a L 1 t + n
  let b := improved a L 1 t - originAt L
  have h₀ : b = (t-Real.sqrt 3*L) • dir a 1 := by
    rw [sub_smul,origin_eq a (Or.inr rfl)]
    unfold b
    rw [improved,Cutoff.admissible.inner a hL ht.le]
    rfl
  have ht' := inner_tangent a hL ht 1
  have he : ⟪Z,dir a 1⟫ = ⟪X,dir a 1⟫ := by
    rw [inner_sub_left,inner_sub_left] at hz
    unfold X
    linarith only [hz]
  constructor
  · have h' : ‖Z - originAt L - b‖^2 = ‖X - originAt L - b‖^2 := by
      rw [norm_sub_sq_real (Z - originAt L) b,norm_sub_sq_real (X - originAt L) b,
        hr,h₀,real_inner_smul_right,
        real_inner_smul_right,hz]
    simpa only [b,X,sub_sub_sub_cancel_right,add_sub_cancel_left] using h'
  rw [ht',inner_sub_left,he]
  unfold X
  rw [inner_add_left,← ht',hn,add_zero,sub_self]

theorem bubble_fiber (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (s : ℝ) (p : Plane) :
    ∃ q, ‖q‖ = ‖p‖ ∧ bubble a L η q = move L s (bubble a L η p) := by
  rcases le_or_gt ((5*L/12)^2) (normSq (bubble a L η p - pole L)) with hx|hx
  · exact ⟨p,rfl,(move_outer hL s hx).symm⟩
  obtain ⟨hp,ht⟩ := active_axis ha hL he hx
  let m := MarkedRound.fourth L η
  let F := MarkedFrame.frame a L 1
  let t := MarkedRound.position L L η p
  let n := MarkedRound.offset F L L η p
  let Z := toSpace (move L s (bubble a L η p))
  have hn : ⟪n,deriv (improved a L 1) t⟫ = 0 := MarkedFrame.frame_normal ha L 1 _ _
  obtain ⟨hr,hz⟩ := fixed_coordinates a L s (improved a L 1 t + n)
  obtain ⟨hnorm,horth⟩ := move_normal (Z := Z) hL ht hn hr hz
  have hm : Z - improved a L 1 t ∈ LinearMap.range (F t).toLinearMap := by
    rw [show F t = MarkedFrame.frame a L 1 t from rfl,MarkedFrame.frame_range ha]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth
  obtain ⟨v,hv⟩ := hm
  change F t v = Z - improved a L 1 t at hv
  have hM : Profile m (L/10000/4) L := (MarkedRound.fourth_verified hL he).1.profile
  have hR : ‖v‖^2 = (m.R ‖p‖)^2 := by
    rw [← (F t).norm_map v,hv,hnorm]
    change ‖F t (revolve m p).1‖ ^ 2 = _
    rw [LinearIsometry.norm_map,hM.image_radius hp]
  obtain ⟨q,hq,hq'⟩ := revolve_surjective_fiber hM ⟨norm_nonneg p,hp⟩ v hR
  have hpos : MarkedRound.position L L η q = t := by
    unfold t MarkedRound.position
    rw [hq]
  refine ⟨q,hq,?_⟩
  have h₁ : finalFourth a L η q = Z := by
    rw [finalFourth,MarkedRound.fourthMap,MarkedRound.offset,hpos]
    change improved a L 1 t + F t (revolve m q).1 = Z
    rw [hq',hv,add_sub_cancel]
  rw [bubble,h₁]
  exact coord_space _

theorem bubble_image (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (s u R : ℝ) :
    (move L s ∘ bubble a L η) '' footprint R u = bubble a L η '' footprint R u := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq,heq⟩ := bubble_fiber ha hL he s p
    exact ⟨q,by simpa [footprint,hq] using hp,heq⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨q,hq,heq⟩ := bubble_fiber ha hL he (-s) p
  refine ⟨q,by simpa [footprint,hq] using hp,?_⟩
  rw [comp_apply,heq]
  simpa only [neg_neg] using move_inverse L (-s) (bubble a L η p)

end SphereQ.Relative.Cycle
end
