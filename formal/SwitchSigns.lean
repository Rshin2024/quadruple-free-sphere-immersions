import SwitchFrame

/-!
# Signs on the one-plane parametrization

The cross products are calculated in the original fixed source coordinates,
including at the three separate feet. Count negatives as the cardinality
of the corresponding subset of the four labels.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)

variable {L η s τ e : ℝ} {i : Fin 3} {k : Signs}

theorem cross_det (A : Plane →L[ℝ] Pt) (u v : Plane) :
    cross (A u) (A v) =
      (u 0*v 1-u 1*v 0) • cross (A (vec (1,0))) (A (vec (0,1))) := by
  have hex (w : Plane) :
      A w = w 0 • A (vec (1,0)) + w 1 • A (vec (0,1)) := by
    rw [← map_smul A,← map_smul A,← map_add]
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hex u,hex v]
  ext <;> simp [cross] <;> ring

theorem normal_site {F : Plane → Pt} (L : ℝ) (i : Fin 3) (p : Plane)
    (hF : DifferentiableAt ℝ F (site L i p)) :
    normal (F ∘ site L i) p = normal F (site L i p) := by
  rw [normal,fderiv_comp p hF ((site_chart L i).smooth.differentiable (by simp) p)]
  change cross (fderiv ℝ F _ (fderiv ℝ (site L i) p (vec (1,0))))
    (fderiv ℝ F _ (fderiv ℝ (site L i) p (vec (0,1)))) = _
  rw [cross_det,source_positive,one_smul]
  rfl

variable (D : Family L)

theorem joined_location (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (i : Fin 3) :
    joined D η k s τ (site L i 0) = origin s + offset L i • approach L i s := by
  rw [joined_site D η k s τ i (by rw [norm_zero]; exact rim_pos D.positive),
    finger_pole D.positive he (hk i) hs.bound]

theorem joined_normal (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (i : Fin 3) :
    normal (joined D η k s τ) (site L i 0) = k i • approach L i s := by
  let p := site L i 0
  have hp : ‖locate L i p‖ < rim L := by
    rw [show p = site L i 0 from rfl,locate_site,norm_zero]; exact rim_pos D.positive
  have ha : DifferentiableAt ℝ (joined D η k s τ) p := by
    have hf := (finger_slice D.positive he (hk i) i s hp.le).comp p
      (locate_chart L i).smooth.contDiffAt
    have h : joined D η k s τ =ᶠ[𝓝 p] arm D η k s τ (labelAt L p) :=
      (tag_neighborhood D he hk p).mono (fun _ h => h _ _ hs)
    rw [(label_finger D.positive).mpr hp,arm_succ] at h
    exact (hf.congr_of_eventuallyEq h).differentiableAt (by simp)
  rw [← normal_site L i 0 ha]
  have h := local_foot D η k s τ i
  rw [normal,h.fderiv_eq]
  exact finger_normal D.positive he (hk i) hs.bound i

theorem ground_normal (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) :
    normal (joined D η k s τ) 0 = (1,0,0) := by
  rw [normal,(marked D he hk hs).2,(marked D he hk hs).2]
  change cross (0,1,0) (0,0,1) = _
  norm_num [cross]

def sourcePoint (L : ℝ) (j : Fin 4) : Plane :=
  Fin.cases (motive:=fun _ => Plane) 0 (fun i => site L i 0) j

def poleSign (e : ℝ) (k : Signs) (j : Fin 4) : ℝ :=
  Fin.cases (motive:=fun _ => ℝ) e k j

def inward (L e : ℝ) (j : Fin 4) : Pt :=
  Fin.cases (motive:=fun _ => Pt) (e,0,0) (fun i => approach L i (e*L)) j

theorem source_tags (hL : 0 < L) (j : Fin 4) : labelAt L (sourcePoint L j) = j := by
  cases j using Fin.cases with
  | zero => exact tag_zero hL (by rw [sourcePoint,Fin.cases_zero,norm_zero]; positivity)
  | succ i =>
    rw [sourcePoint,Fin.cases_succ,label_finger hL,locate_site,norm_zero]
    exact rim_pos hL

theorem source_injective (hL : 0 < L) : Function.Injective (sourcePoint L) :=
  Function.LeftInverse.injective (g:=labelAt L) (source_tags hL)

theorem signs_actual (he : widthOK L η) (hk : Good k) (ha : Sign e) (j : Fin 4) :
    normal (joined D η k (e*L) 1) (sourcePoint L j) =
      poleSign e k j • inward L e j := by
  have hs := stage_end D.positive ha
  cases j using Fin.cases with
  | zero =>
    rw [sourcePoint,Fin.cases_zero,ground_normal D he hk hs,poleSign,Fin.cases_zero,
      inward,Fin.cases_zero]
    rcases ha with rfl|rfl <;> simp
  | succ i =>
    rw [sourcePoint,Fin.cases_succ,joined_normal D he hk hs,poleSign,Fin.cases_succ,
      inward,Fin.cases_succ]

theorem inward_unit (ha : Sign e) (L : ℝ) (j : Fin 4) : distSq 0 (inward L e j) = 1 := by
  cases j using Fin.cases with
  | zero => simp [distSq,inward,ha.sq]
  | succ i => rw [inward,Fin.cases_succ,approach_unit]

theorem inward_frame (hL : 0 < L) (ha : Sign e) :
    inward L e 0 = (e,0,0) ∧ inward L e 1 = (0,1,0) ∧
    inward L e 2 = (0,0,1) ∧
    inward L e 3 = (-e / Real.sqrt 3,-1 / Real.sqrt 3,-1 / Real.sqrt 3) :=
  ⟨rfl,approach_y _ _,approach_z _ _, diagonal hL ha⟩

theorem source_poles (he : widthOK L η) (hk : Good k) (ha : Sign e) :
    let F := joined D η k (e*L) 1
    (∀ j : Fin 3, F (sourcePoint L j.castSucc) = origin (e*L)) ∧
      F (sourcePoint L 3) = origin (e*L) + (L/10000) • inward L e 3 := by
  have hs := stage_end D.positive ha
  constructor
  · intro j
    fin_cases j
    · exact (marked D he hk hs).1
    · have h := joined_location D he hk hs 0
      simp only [offset, show (0:Fin 3) ≠ 2 by decide,if_false,zero_smul,add_zero] at h
      exact h
    · have h := joined_location D he hk hs 1
      simp only [offset, show (1:Fin 3) ≠ 2 by decide,if_false,zero_smul,add_zero] at h
      exact h
  · exact joined_location D he hk hs 2

def negatives (e : ℝ) (k : Signs) : ℕ :=
  (Finset.univ.filter (fun j => poleSign e k j = -1)).card

theorem sign_change (k : Signs) :
    negatives (-1) k = negatives 1 k + 1 ∧
    poleSign (-1) k 3 = poleSign 1 k 3 ∧ poleSign 1 k 3 = k 2 := by
  refine ⟨?_,rfl,rfl⟩
  have he : (Finset.univ.filter (fun j => poleSign (-1) k j = -1)) =
      insert (0:Fin 4) (Finset.univ.filter (fun j => poleSign 1 k j = -1)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and]
    cases j using Fin.cases <;> simp [poleSign]
  rw [negatives,he,Finset.card_insert_of_notMem (by rw [Finset.mem_filter]; norm_num [poleSign]),negatives]

end WallSwitch
end
