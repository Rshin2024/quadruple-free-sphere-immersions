import PlacementClass
import EventChamber
import SwitchRealized

/-!
# Turning the terminal chart into four stationary tubes

The first three tubes run back along the negative coordinate axes from
the pole. The fourth uses the actual shortened station map, frame and
bent axis of the chart calculation. Near the pole all four have exactly
the requested rigid Euclidean ports.
-/

noncomputable section
open Set Filter Function Metric ChartMovie MarkedDisks MarkedBend
open MarkedBendBridge.Shorten
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Convert
open Tubes (J Section Placement TubesAt Width)
open Attachments (Kit Valid Sized Fits Represents Stations direction)
open Sleeves (Port Euclidean Straight)

def splitFour {α : Type} (g : Fin 3 → α) (h : α) : J → α :=
  Fin.lastCases (motive := fun _ => α) h g

@[simp] theorem split_first {α : Type} (g : Fin 3 → α) (h : α) (i : Fin 3) :
    splitFour g h i.castSucc = g i := Fin.lastCases_castSucc _

@[simp] theorem split_last {α : Type} (g : Fin 3 → α) (h : α) :
    splitFour g h 3 = h := Fin.lastCases_last

def stop (L : ℝ) : Width := splitFour (fun _ => L) (20*L)
def join (L : ℝ) : Width := splitFour (fun _ => L/10) (L/2)
def rim (L : ℝ) : Width := fun _ => L

def mark (L : ℝ) (i : J) (p : P) : Planes :=
  splitFour (fun k => Sum.inl (k,center L+p)) (Sum.inr p) i

@[simp] theorem mark_first (L : ℝ) (i : Fin 3) (p : P) :
    mark L i.castSucc p = Sum.inl (i,center L+p) := split_first _ _ _

@[simp] theorem mark_last (L : ℝ) (p : P) : mark L 3 p = Sum.inr p := split_last _ _

theorem label_mark (L : ℝ) (i : J) (p : P) : label (mark L i p) = i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change label (mark L 3 p) = 3
    rw [mark_last]
    rfl
  · rw [mark_first]
    rfl

theorem mark_injective (L : ℝ) (i : J) : Injective (mark L i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Injective (mark L 3)
    intro p q hp
    simpa using hp
  · intro p q hp
    simpa using hp

theorem mark_onto (L : ℝ) (q : Planes) : ∃ i p, mark L i p = q := by
  rcases q with ⟨i,p⟩|p
  · exact ⟨i.castSucc,p-center L,by simp⟩
  · exact ⟨3,p,mark_last _ _⟩

def firstPort (i : Fin 3) : Section →L[ℝ] Y :=
  (frame i).comp (ContinuousLinearEquiv.prodComm ℝ ℝ P).toContinuousLinearMap

def lastPort (a : Fin 3 → ℝ) : Section →L[ℝ] Y :=
  coordMap.comp (((ContinuousLinearMap.fst ℝ ℝ P).smulRight (MarkedFrame.ν a 1)) +
    (MarkedFrame.straight a 1).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ P))

def portMap (a : Fin 3 → ℝ) : J → Section →L[ℝ] Y := splitFour firstPort (lastPort a)

theorem first_port (i : Fin 3) (z : Section) :
    firstPort i z = place i (-z.1) (z.2 0) (z.2 1) := rfl

theorem last_port (a : Fin 3 → ℝ) (z : Section) :
    lastPort a z = FourDisk.coords (z.1 • MarkedFrame.ν a 1 + MarkedFrame.straight a 1 z.2) :=
  rfl

variable {a : Fin 3 → ℝ} {L q : ℝ}

theorem port_length (ha : signOK a) (i : J) (z : Section) :
    normSq (portMap a i z) = z.1^2 + ‖z.2‖^2 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change normSq (portMap a 3 z) = _
    rw [portMap,split_last,last_port,FourDisk.sq_formula,norm_add_sq_real,
      real_inner_smul_left,real_inner_comm,MarkedFrame.straight_normal ha,
      norm_smul,MarkedFrame.unit ha,LinearIsometry.norm_map,Real.norm_eq_abs]
    simp
  · rw [portMap,split_first,first_port,normSq_place,plane_norm,neg_sq,add_assoc]

theorem port_axis (a : Fin 3 → ℝ) (i : J) (q : ℝ) :
    portMap a i (q,0) = q • direction i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change portMap a 3 (q,0) = q • direction 3
    rw [portMap,split_last,last_port]
    have hd : coordMap (MarkedFrame.ν a 1) = direction 3 :=
      Prod.ext (MarkedBendBridge.dir_end a 0)
        (Prod.ext (MarkedBendBridge.dir_end a 1) (MarkedBendBridge.dir_end a 2))
    change coordMap (q • MarkedFrame.ν a 1 + MarkedFrame.straight a 1 0) = _
    rw [map_zero,add_zero,map_smul,hd]
  · rw [portMap,split_first,first_port]
    fin_cases j <;> simp [place,Attachments.direction]

theorem port_equiv (ha : signOK a) (i : J) :
    ∃ T : Port, Euclidean (direction i) T ∧ ∀ z, T z = portMap a i z := by
  let B := portMap a i
  have hi : Injective B := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have he := port_length ha i z
    rw [show portMap a i z = 0 from hz] at he
    have he' : z.1^2 + ‖z.2‖^2 = 0 := he.symm.trans (by simp [normSq])
    exact Prod.ext (by change z.1 = 0; nlinarith [sq_nonneg ‖z.2‖])
      (norm_eq_zero.mp (by nlinarith [sq_nonneg z.1]))
  have hdim : Module.finrank ℝ Section = Module.finrank ℝ Y := by
    simp [Tubes.Section,P,Y,Module.finrank_prod]
  have hu : Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := B.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hi,hu⟩).toContinuousLinearEquiv,
    ⟨port_length ha i,port_axis a i⟩,fun _ => rfl⟩


def bendInput (L : ℝ) (z : Section) : P × ℝ := (z.2, move L L z.1)

def bent (a : Fin 3 → ℝ) (L : ℝ) := coordMap ∘ MarkedFrame.chart a L 1 ∘ bendInput L

def solid (a : Fin 3 → ℝ) (L : ℝ) : TubesAt :=
  splitFour (fun i z => pole L + firstPort i z) (bent a L)

theorem solid_first (a : Fin 3 → ℝ) (L : ℝ) (i : Fin 3) (z : Section) :
    solid a L i.castSucc z = pole L + firstPort i z := by rw [solid,split_first]

theorem solid_last (a : Fin 3 → ℝ) (L : ℝ) (z : Section) :
    solid a L 3 z = bent a L z := by rw [solid,split_last]

theorem bend_smooth (L : ℝ) : ContDiff ℝ ∞ (bendInput L) :=
  contDiff_snd.prodMk ((move_smooth L).comp (contDiff_const.prodMk contDiff_fst))

theorem solid_smooth (ha : signOK a) (L : ℝ) (i : J) : ContDiff ℝ ∞ (solid a L i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (solid a L 3)
    rw [solid,split_last]
    exact coordMap.contDiff.comp ((MarkedFrame.chart_slice_smooth ha L 1).comp (bend_smooth L))
  · rw [solid,split_first]
    exact contDiff_const.add (firstPort j).contDiff

theorem bend_input_rank (hL : 0 < L) (z : Section) :
    Injective (fderiv ℝ (bendInput L) z) := by
  have hd := ((move_deriv L L z.1).hasFDerivAt.comp z hasFDerivAt_fst)
  have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk hd
  have hp := move_pos hL (right_mem_Icc.mpr hL.le) z.1
  rw [(move_deriv _ _ _).deriv] at hp
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change fderiv ℝ (fun z : Section => (z.2,(move L L ∘ Prod.fst) z)) z v = 0 at hv
  rw [he.fderiv] at hv
  change (v.2,v.1 * (1 + Real.sqrt 3 * L * deriv (taper L) z.1)) = (0,0) at hv
  exact Prod.ext ((mul_eq_zero.mp (Prod.mk.inj hv).2).resolve_right hp.ne') (Prod.mk.inj hv).1

theorem bent_rank (ha : signOK a) (hL : 0 < L) (hq : 0 ≤ q) :
    Injective (fderiv ℝ (bent a L) (q,0)) := by
  have hm : 0 ≤ move L L q := by
    have h := (move_strict hL (right_mem_Icc.mpr hL.le)).monotone hq
    rw [move_first hL (by positivity : 0 ≤ L/8),MarkedBendBridge.station,add_zero] at h
    exact (by positivity : 0 ≤ Real.sqrt 3 * L).trans h
  have hk : Injective (fderiv ℝ (MarkedFrame.chart a L 1) (bendInput L (q,0))) := by
    apply MarkedFrame.chart_regular ha hL (right_mem_Icc.mpr zero_le_one)
    change EntireStem.Allowed a L 1 (move L L q) (MarkedFrame.frame a L 1 (move L L q) 0)
    rw [map_zero]
    exact ⟨by linarith,by simp [hL.le],fun _ => by rw [norm_zero]; positivity,inner_zero_left _⟩
  have hs := MarkedFrame.chart_slice_smooth ha L 1
  have hc : Injective (fderiv ℝ (⇑coordMap) (MarkedFrame.chart a L 1 (bendInput L (q,0)))) := by
    rw [coordMap.fderiv]
    exact FourDisk.coords_injective
  exact WallSwitch.rank_comp (hs.comp (bend_smooth L)).contDiffAt coordMap.contDiff.contDiffAt
    (WallSwitch.rank_comp (bend_smooth L).contDiffAt hs.contDiffAt (bend_input_rank hL _) hk) hc

theorem solid_rank (ha : signOK a) (hL : 0 < L) (i : J) (hq : 0 ≤ q) :
    Injective (fderiv ℝ (solid a L i) (q,0)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Injective (fderiv ℝ (solid a L 3) _)
    rw [solid,split_last]
    exact bent_rank ha hL hq
  · rw [solid,split_first,fderiv_const_add,(firstPort j).fderiv]
    exact (frame_injective j).comp (ContinuousLinearEquiv.prodComm ℝ ℝ P).injective

theorem solid_rigid (ha : signOK a) (hL : 0 < L) (i : J) (z : Section)
    (hq : |z.1| < L/10) : solid a L i z = pole L + portMap a i z := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change solid a L 3 z = pole L + portMap a 3 z
    have hu : z.1 ≤ L/8 := by linarith [(abs_lt.mp hq).2]
    have ht : MarkedBendBridge.station L z.1 ≤ 4*L := by
      unfold MarkedBendBridge.station
      linarith [MarkedBendBridge.station_bound hL le_rfl]
    rw [solid_last,portMap,split_last,last_port]
    change coordMap (improved a L 1 (move L L z.1) +
      MarkedFrame.frame a L 1 (move L L z.1) z.2) =
      pole L + coordMap (z.1 • MarkedFrame.ν a 1 + MarkedFrame.straight a 1 z.2)
    rw [move_first hL hu,MarkedFrame.frame_inner ha hL ht,
      MarkedBendBridge.inner_center a hL (.inr rfl) ht,add_assoc,map_add]
    rfl
  · rw [solid_first,portMap,split_first]

end SphereQ.Convert
end
#print axioms SphereQ.Convert.solid_rank
#print axioms SphereQ.Convert.solid_rigid
