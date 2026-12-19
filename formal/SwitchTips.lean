import SwitchSupport

/-!
# Identification of the three ordinary terminal sheets

Coordinates here are relative to (eL,0,0) in the ordered frame
(e eₓ,eᵧ,e_z), where e is either sign. The equivalences use the labels
of actual source points of the joined map.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK fine)
open MarkedRound (hits localTip localTip_iff)
open MarkedTips (sqLen)
open MarkedBendBridge (rearRadius)

variable {L η s τ e x y z : ℝ} {i : Fin 3} {k : Signs} {p : Plane} {X : Pt}

def framed (L e x y z : ℝ) : Pt := (e*L + e*x,y,z)

theorem framed_dist (ha : Sign e) (L x y z : ℝ) :
    distSq (e*L) (framed L e x y z) = sqLen x y z := by
  simp [distSq,framed,sqLen,mul_pow,ha.sq]

theorem framed_nonzero (hL : 0 < L) (ha : Sign e) (hx : sqLen x y z ≤ (L/3)^2) :
    (framed L e x y z).1 ≠ 0 := by
  have h := (abs_le.mp (MarkedRound.local_bound hL hx)).1
  change e*L + e*x ≠ 0
  rw [← mul_add]
  exact mul_ne_zero (by rcases ha with rfl|rfl <;> norm_num) (by linarith)

def ordinary (L η x y z : ℝ) : Prop :=
  0 ≤ -x ∧ y^2+z^2 = rearRadius (L/100) η (-x-L/100)^2

theorem hit_finger (D : Family L) (η : ℝ) (k : Signs) (s τ : ℝ) (i : Fin 3) (X : Pt) :
    hits (labelAt L) (joined D η k s τ) X i.succ ↔
      ∃ p, ‖p‖ < rim L ∧ finger L η (k i) i s p = X := by
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ⟨_,(label_finger D.positive).mp hp,(joined_finger D η k s τ hp).symm.trans hx⟩
  rintro ⟨p,hp,hx⟩
  exact ⟨site L i p,(label_finger D.positive).mpr (by rwa [locate_site]),
    (joined_site D η k s τ i hp).trans hx⟩

theorem hit_front (D : Family L) (he : widthOK L η) (hk : Good k) (hs : |s| ≤ L)
    (i : Fin 3) (τ : ℝ) (hx : distSq s X ≤ (L/3)^2) :
    hits (labelAt L) (joined D η k s τ) X i.succ ↔
      ∃ Z, Section L η i Z ∧ front L i s Z = X := by
  rw [hit_finger,finger_iff D.positive he (hk i) hs i hx]

theorem hit_axial (D : Family L) (η : ℝ) (k : Signs) (hs : Stage L s τ)
    (hx : X.1 ≠ 0) :
    hits (labelAt L) (joined D η k s τ) X 0 ↔ X ∈ range (axial D s τ) := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,(joined_wall D η k s τ hp).symm.trans h⟩
  rintro ⟨p,h⟩
  have hp : ‖p‖ < 6*L := by
    by_contra! ht
    rw [axial_fixed D hs (by linarith [D.positive])] at h
    exact hx (congrArg Prod.fst h.symm)
  exact ⟨p,tag_zero D.positive hp,(joined_wall D η k s τ (tag_zero D.positive hp)).trans h⟩

theorem axial_range (D : Family L) (ha : Sign e) :
    framed L e x y z ∈ range (axial D (e*L) 1) ↔
      (L+x,L+y,L+z) ∈ range (D.patch L 1 0) := by
  have h := rounding D.positive (τ:=1) ⟨zero_le_one,le_rfl⟩
  have hh : recenter e L (L+x,L+y,L+z) = framed L e x y z := by
    simp [recenter,framed,mul_add]
  constructor
  · rintro ⟨p,hp⟩
    rw [axial_rep D h,← hh] at hp
    exact ⟨p+center L,(recenter_chart ha L).inj hp⟩
  rintro ⟨p,hp⟩
  exact ⟨p-center L,by rw [axial_rep D h,sub_add_cancel,hp,hh]⟩

theorem ordinary_relation (hL : 0 < L) (he : widthOK L η)
    (hx : sqLen x y z ≤ (L/3)^2) :
    (L+x,L+y,L+z) ∈ range ((bundle hL he).patch L 1 0) ↔ ordinary L η x y z := by
  let D := bundle hL he
  have h := rounding hL (τ:=1) ⟨zero_le_one,le_rfl⟩
  have hr := D.relation_iff h 0 (-x) (vec (y,z))
  rw [plane_norm,vec_zero,vec_one,sub_neg_eq_add,MarkedDisks.place] at hr
  rw [← hr, Family.relation, if_neg one_ne_zero]
  simp only [MarkedGraph.rounded,MarkedGraph.mix,sub_self,zero_mul,zero_add,one_mul]
  have hw : -x < L - η := by linarith [(abs_le.mp (MarkedRound.local_bound hL hx)).1,he.2]
  exact (MarkedRound.retained_sizes hL (fine he 0)).pre_elbow hw

theorem end_x (hL : 0 < L) (he : widthOK L η) (k : Signs) (ha : Sign e)
    (hx : sqLen x y z ≤ (L/3)^2) :
    hits (labelAt L) (joined (bundle hL he) η k (e*L) 1) (framed L e x y z) 0 ↔
      ordinary L η x y z := by
  rw [hit_axial _ _ _ (stage_end hL ha) (framed_nonzero hL ha hx),axial_range _ ha,
    ordinary_relation hL he hx]

theorem front_y (L s : ℝ) (Z : Pt) :
    front L 0 s Z = (Z.1+s,-Z.2.1,-Z.2.2) := by simp [front,slope,place,a,b]

theorem front_z (L s : ℝ) (Z : Pt) :
    front L 1 s Z = (Z.1+s,Z.2.2,-Z.2.1) := by simp [front,slope,place,a,b]

theorem end_y (D : Family L) (he : widthOK L η) (hk : Good k) (ha : Sign e)
    (hx : sqLen x y z ≤ (L/3)^2) :
    hits (labelAt L) (joined D η k (e*L) 1) (framed L e x y z) 1 ↔
      ordinary L η y z x := by
  rw [show (1:Fin 4) = (0:Fin 3).succ from rfl,hit_front D he hk (stage_end D.positive ha).bound
    0 1 (by rw [framed_dist ha]; exact hx)]
  constructor
  · rintro ⟨⟨u,q,v⟩,h,hf⟩
    rw [front_y] at hf
    have hu : u = e*x := by
      have h' : u+e*L = e*L+e*x := congrArg Prod.fst hf
      linarith
    have hq : -q = y := congrArg (fun X : Pt => X.2.1) hf
    have hv : -v = z := congrArg (fun X : Pt => X.2.2) hf
    rw [← hq, ← hv]
    simpa [ordinary,Section,offset,rad,hu,mul_pow,ha.sq,add_comm] using h
  · intro h
    refine ⟨(e*x,-y,-z),?_,?_⟩
    · simpa [ordinary,Section,offset,rad,mul_pow,ha.sq,add_comm] using h
    · simp [front_y,framed,add_comm]

theorem end_z (D : Family L) (he : widthOK L η) (hk : Good k) (ha : Sign e)
    (hx : sqLen x y z ≤ (L/3)^2) :
    hits (labelAt L) (joined D η k (e*L) 1) (framed L e x y z) 2 ↔
      ordinary L η z x y := by
  rw [show (2:Fin 4) = (1:Fin 3).succ from rfl,hit_front D he hk (stage_end D.positive ha).bound
    1 1 (by rw [framed_dist ha]; exact hx)]
  constructor
  · rintro ⟨⟨u,q,v⟩,h,hf⟩
    rw [front_z] at hf
    have hu : u = e*x := by
      have h' : u+e*L = e*L+e*x := congrArg Prod.fst hf
      linarith
    have hq : -q = z := congrArg (fun X : Pt => X.2.2) hf
    have hv : v = y := congrArg (fun X : Pt => X.2.1) hf
    rw [← hq, ← hv]
    simpa [ordinary,Section,offset,rad,hu,mul_pow,ha.sq] using h
  · intro h
    refine ⟨(e*x,-z,y),?_,?_⟩
    · simpa [ordinary,Section,offset,rad,mul_pow,ha.sq] using h
    · simp [front_z,framed,add_comm]

end WallSwitch
end
