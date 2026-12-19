import ConvertFrame

/-!
# Equality of the terminal model with the tube formulas

The old feet are centred at (L,L) on the three retained parameter
planes, and at zero on the fourth plane. Their common source rim is L.
The local parameter change is a translation for each retained disk.
The fourth uses exactly the meridian offset L/10000 of the endpoint.
-/

noncomputable section
open Set Filter Function Metric ChartMovie MarkedDisks MarkedProfile
open MarkedBendBridge.Shorten
open scoped ContDiff Topology Manifold
namespace SphereQ.Convert
open Tubes (J Section Width)

def old (a : Fin 3 → ℝ) (L : ℝ) (i : J) (p : P) : Y :=
  baseline a L 2 (mark L i p)

def sectionAt (L η : ℝ) := Tubes.parameters L (stop L) (join L) (fun _ => η)

variable {a : Fin 3 → ℝ} {L η : ℝ} {p : P}

theorem old_first (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (p : P) :
    old a L i.castSucc p = original i (center L + p) := by
  rw [old,mark_first]
  rfl

theorem old_last (a : Fin 3 → ℝ) (L : ℝ) (p : P) :
    old a L 3 p = FourDisk.coords (flatChart a (p,20*L)) := by
  rw [old,mark_last,baseline,standard,
    rim_end (Real.smoothTransition.one_of_one_le (by norm_num : 1 ≤ (2 : ℝ)+2))]

theorem old_affine (a : Fin 3 → ℝ) (L : ℝ) (i : J) :
    ∃ (A : P →L[ℝ] Y) (y : Y), Injective A ∧ ∀ p, old a L i p = y + A p := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · obtain ⟨A,v,hi,_,he⟩ := plane_form a L none
    exact ⟨A,v 2,hi,fun p => by
      change old a L 3 p = _
      rw [old,mark_last]
      exact he 2 p⟩
  · obtain ⟨A,v,hi,_,he⟩ := plane_form a L (some j)
    refine ⟨A,v 2 + A (center L),hi,fun p => ?_⟩
    rw [old,mark_first,add_assoc,← map_add]
    exact he 2 _

theorem old_smooth (a : Fin 3 → ℝ) (L : ℝ) (i : J) : ContDiff ℝ ∞ (old a L i) := by
  obtain ⟨A,y,_,he⟩ := old_affine a L i
  rw [funext he]
  exact contDiff_const.add A.contDiff

theorem old_rank (a : Fin 3 → ℝ) (L : ℝ) (i : J) (p : P) :
    Injective (fderiv ℝ (old a L i) p) := by
  obtain ⟨A,y,hi,he⟩ := old_affine a L i
  rw [funext he,fderiv_const_add,A.fderiv]
  exact hi

theorem old_bound (ha : signOK a) (hL : 0 < L) (i : J) (hp : ‖p‖ ≤ 3*L) :
    normSq (old a L i p) ≤ (60*L)^2 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change normSq (old a L 3 p) ≤ _
    rw [old_last,FourDisk.sq_formula,flat_norm ha]
    nlinarith [sq_nonneg L,norm_nonneg p]
  · have hc : ‖center L‖ ≤ 2*L := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [plane_norm,center_apply,center_apply]
      nlinarith [sq_nonneg L]
    rw [old_first,normSq_original]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((norm_add_le _ _).trans (by linarith))

theorem solid_base (ha : signOK a) (hL : 0 < L) (i : J) (p : P) :
    solid a L i (stop L i,p) = old a L i p := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change solid a L 3 (stop L 3,p) = old a L 3 p
    rw [solid_last,stop,split_last,old_last]
    change coordMap (MarkedBend.improved a L 1 (move L L (20*L)) +
      MarkedFrame.frame a L 1 (move L L (20*L)) p) = _
    rw [move_last hL (by linarith : 23*L/8 ≤ 20*L),
      MarkedFrame.outer_fixed ha hL (by linarith : 6*L ≤ 20*L)]
    rfl
  · rw [solid_first,stop,split_first,old_first,first_port]
    fin_cases j <;> simp [pole,place,original]


theorem section_first (L η : ℝ) (i : Fin 3) (p : P) :
    sectionAt L η i.castSucc p =
      let R := revolve (MarkedRound.model (L/100) η (L/10) L) p
      (R.2,R.1) := by
  simp only [sectionAt,Tubes.parameters,Tubes.meridian,stop,join,split_first,Tubes.rad,
    Tubes.shift,show i.castSucc ≠ 3 from Fin.castSucc_ne_last i,if_false,add_zero,sub_zero]

theorem section_last (L η : ℝ) (p : P) :
    sectionAt L η 3 p =
      let R := revolve (MarkedRound.fourth L η) p
      (R.2-L/10000,R.1) := by
  simp only [sectionAt,Tubes.parameters,Tubes.meridian,stop,join,split_last,Tubes.rad,
    Tubes.shift,if_true,MarkedRound.fourth]

theorem terminal_disk (a : Fin 3 → ℝ) (L η : ℝ) (i : J) (p : P) :
    solid a L i (sectionAt L η i p) = target a L η (mark L i p) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change solid a L 3 (sectionAt L η 3 p) = target a L η (mark L 3 p)
    rw [solid_last,section_last,mark_last]
    rfl
  · rw [solid_first,section_first,mark_first,target,MarkedDisks.disk,add_sub_cancel_left]
    rfl

theorem terminal_flat (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (i : J) (hp : L ≤ ‖p‖) :
    target a L η (mark L i p) = old a L i p := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change target a L η (mark L 3 p) = old a L 3 p
    have hc := local_comparison hL he ha
    rw [old,mark_last,← hc.finish 2 le_rfl]
    exact hc.collar₄ 2 p (by linarith [he.2])
  · rw [old,mark_first,target,baseline]
    have hsize := MarkedRound.retained_sizes hL (show η ∈ Ioc 0 (L/10000) from
      ⟨he.1,by linarith [he.2]⟩)
    have hb := hsize.flat (t := ‖center L+p-center L‖) (by
      rw [add_sub_cancel_left]
      linarith [he.2])
    exact disk_flat hb.1 hb.2 j

end SphereQ.Convert
end
#print axioms SphereQ.Convert.terminal_disk
#print axioms SphereQ.Convert.solid_base
#print axioms SphereQ.Convert.terminal_flat
