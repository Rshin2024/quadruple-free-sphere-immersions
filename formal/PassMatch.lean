import PassValid

/-!
# Equality of the Kit attachment and the switch endpoint

Both formulas have the same values on the four source disks. Outside
them the graft agrees with the original immersion. The result is equality
as functions on the sphere, with no change of source parametrization.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments.Pass
open Tubes (J Section Width)
open Sleeves (Straight Euclidean Port)
open WallSwitch (Sign Ambient Wall)

variable {u : U} {L e c η q : ℝ} {f : Map} {C : Ambient} {x : S}
    {k : WallSwitch.Signs} {i : Fin 3} {j : J} {p : P} {z : Section}

open ChartMovie (widthOK)
open MarkedProfile (revolve)

theorem axial_profile (hL : 0 < L) (hη : widthOK L η) :
    Tubes.meridian L (stop L) (seam L) (fun _ => η) 0 =
      (WallSwitch.bundle hL hη).m 0 := by
  simp only [Tubes.meridian,stop_first,Tubes.shift,Tubes.rad,show (0:J) ≠ 3 by decide,
    if_false,add_zero]
  rfl

theorem other_profile (L η : ℝ) (i : Fin 3) :
    Tubes.meridian L (stop L) (seam L) (fun _ => η) i.succ = WallSwitch.shell L η i := by
  rw [Tubes.meridian,stop_next]
  fin_cases i <;> simp [Tubes.rad,Tubes.shift,WallSwitch.shell,WallSwitch.rad,WallSwitch.offset,seam]

theorem raw_axial (hL : 0 < L) (e : ℝ) (hη : widthOK L η)
    (k : WallSwitch.Signs) (hp : ‖p‖ < WallSwitch.rim L) :
    raw L e k 0 (Tubes.parameters L (stop L) (seam L) (fun _ => η) 0 p) =
    WallSwitch.joined (WallSwitch.bundle hL hη) η k (e*L) 1 (slot L 0 p) := by
  let D := WallSwitch.bundle hL hη
  have ht : ‖p + center L - center L‖ ≤ 2*(L/10) := by
    rw [add_sub_cancel_right];exact hp.le
  have htag : WallSwitch.labelAt L p = 0 := WallSwitch.tag_zero hL
    (hp.trans (by unfold WallSwitch.rim;linarith))
  have h := rounding hL (τ:=1) ⟨zero_le_one,le_rfl⟩
  rw [slot_first,WallSwitch.joined_wall _ _ _ _ _ htag,WallSwitch.axial_rep _ h,
    D.terminal 0 _ ht,disk_place,raw_first]
  simp only [Tubes.parameters,axial_profile hL hη,add_sub_cancel_right,WallSwitch.recenter,
    MarkedDisks.place,Tubes.shift,show (0:J) ≠ 3 by decide,if_false,sub_zero,add_sub_cancel_left]
  rfl

theorem raw_other (hL : 0 < L) (e : ℝ) (hη : widthOK L η) (k : WallSwitch.Signs)
    (i : Fin 3) (hp : ‖p‖ < WallSwitch.rim L) :
    raw L e k i.succ (Tubes.parameters L (stop L) (seam L) (fun _ => η) i.succ p) =
    WallSwitch.joined (WallSwitch.bundle hL hη) η k (e*L) 1 (slot L i.succ p) := by
  have hs : Tubes.shift L i.succ = WallSwitch.offset L i := by
    fin_cases i <;> simp [Tubes.shift,WallSwitch.offset]
  rw [slot_next,WallSwitch.joined_site _ _ _ _ _ _ hp,raw_next]
  simp only [Tubes.parameters,other_profile,hs]
  rfl

theorem match_disk (H : Wall f x u C L) (ha : Sign e) (hη : widthOK L η)
    (k : WallSwitch.Signs) (j : J) (hp : ‖p‖ < WallSwitch.rim L) :
    let K := kit C x L ha k
    Tubes.disk K.tube L K.stop (seam L) (fun _ => η) j p =
      WallSwitch.attachment f C (WallSwitch.bundle H.positive hη) η k e (K.foot j p) := by
  have hs : ‖slot L j p‖ ≤ 12*L := by linarith [slot_bound H.positive hp.le j,H.positive]
  change C.toWorld (raw L e k j (Tubes.parameters L (stop L) (seam L) (fun _ => η) j p)) =
    WallSwitch.graft f C L _ (WallSwitch.patch x (slot L j p))
  rw [H.graft_chart _ hs]
  apply congrArg C.toWorld
  cases j using Fin.cases with
  | zero => exact raw_axial H.positive e hη k hp
  | succ i => exact raw_other H.positive e hη k i hp

theorem match_outside (H : Wall f x u C L) (ha : Sign e) (hη : widthOK L η)
    (k : WallSwitch.Signs) {y : S}
    (hy : ∀ j p, ‖p‖ < WallSwitch.rim L → WallSwitch.patch x (slot L j p) ≠ y) :
    WallSwitch.attachment f C (WallSwitch.bundle H.positive hη) η k e y = f y := by
  let D := WallSwitch.bundle H.positive hη
  rw [WallSwitch.attachment,WallSwitch.graft]
  split
  · rename_i hh
    have hb : WallSwitch.distSq 0 (WallSwitch.coords f C y) ≤ (20*L)^2 := by nlinarith
    let p := WallSwitch.code f C y
    have hY : y = WallSwitch.patch x p := (H.exact hb).2
    have h0 : WallSwitch.rim L ≤ ‖p‖ :=
      le_of_not_gt (fun h => hy 0 p h hY.symm)
    have hx : WallSwitch.labelAt L p = 0 := by
      rw [WallSwitch.label_wall]
      intro i
      by_contra! h
      exact hy i.succ _ h (by rw [slot_next,WallSwitch.site_locate]; exact hY.symm)
    change C.toWorld (WallSwitch.joined D η k (e*L) 1 p) = _
    rw [WallSwitch.joined_wall _ _ _ _ _ hx,
      WallSwitch.axial_fixed _ (WallSwitch.stage_end H.positive ha) h0]
    exact (H.old hb).symm
  rfl

theorem apply_eq (H : Wall f x u C L) (ha : Sign e) (hη : widthOK L η)
    (k : WallSwitch.Signs) :
    (kit C x L ha k).apply f (seam L) L η =
      WallSwitch.attachment f C (WallSwitch.bundle H.positive hη) η k e := by
  funext y
  rw [Kit.apply,Tubes.attach]
  unfold Tubes.coding
  let K := kit C x L ha k
  by_cases h : ∃ z, Tubes.AtFoot K.foot K.rim y z
  · rw [dif_pos h]
    exact (match_disk H ha hη k h.choose.1 h.choose_spec.1).trans
      (congrArg (WallSwitch.attachment f C (WallSwitch.bundle H.positive hη) η k e) h.choose_spec.2)
  rw [dif_neg h]
  exact (match_outside H ha hη k (fun j p hp he => h ⟨(j,p),hp,he⟩)).symm

theorem same_class (H : Wall f x u C L) (hk : WallSwitch.Good k) (hf : Good u f) (hu : IsOpen u)
    {a b : Classes u}
    (h0 : Represents u f (kit C x L (e:=1) (Or.inr rfl) k) (seam L) a)
    (h1 : Represents u f (kit C x L (e:= -1) (Or.inl rfl) k) (seam L) b) :
    a = b := by
  have ha : Sign 1 := Or.inr rfl
  have hb : Sign (-1) := Or.inl rfl
  have h₀ := (sized H ha hk).original_class (valid H ha hk) hf hu h0
  have h₁ := (sized H hb hk).original_class (valid H hb hk) hf hu h1
  have hw : ∀ᶠ η in 𝓝[>] (0:ℝ), widthOK L η := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < L/1000000 by linarith [H.positive]))] with η hη hη'
    exact ⟨hη,hη'.le⟩
  obtain ⟨η,hη,h₀',h₁'⟩ := (hw.and (h₀.and h₁)).exists
  rw [apply_eq H ha hη k] at h₀'
  rw [apply_eq H hb hη k] at h₁'
  exact h₀'.unique h₁' (H.passage (WallSwitch.bundle H.positive hη) hη hk hf)

end SphereQ.Attachments.Pass
end
#print axioms SphereQ.Attachments.Pass.apply_eq
#print axioms SphereQ.Attachments.Pass.same_class
