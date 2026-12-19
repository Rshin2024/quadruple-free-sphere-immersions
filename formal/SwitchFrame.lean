import SwitchSupport

/-!
# Oriented pole frames and the count of negative signs

Compute the cross product of the two actual derivatives in positive
source coordinates. The local coordinate change at each return has
determinant one. The signs at the translating poles are therefore
obtained from the disk maps themselves.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)

variable {L η s τ e c : ℝ} {i : Fin 3} {k : Signs}

def cross (X Y : Pt) : Pt :=
  (X.2.1*Y.2.2-X.2.2*Y.2.1, X.2.2*Y.1-X.1*Y.2.2, X.1*Y.2.1-X.2.1*Y.1)

def normal (F : Plane → Pt) (p : Plane) : Pt :=
  cross (fderiv ℝ F p (vec (1,0))) (fderiv ℝ F p (vec (0,1)))

def approach (L : ℝ) (i : Fin 3) (s : ℝ) : Pt :=
  place i (-sn (slope L i s),-cs (slope L i s),0)

def tangentMap (L c : ℝ) (i : Fin 3) (s : ℝ) : Plane × ℝ →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Q => place i (spin (slope L i s) (seat c 0 Q))
    map_add' := by
      intro x y
      ext <;> simp [place,spin,seat] <;> ring
    map_smul' := by
      intro r x
      ext <;> simp [place,spin,seat] <;> ring }

theorem approach_unit (L : ℝ) (i : Fin 3) (s : ℝ) :
    distSq 0 (approach L i s) = 1 := by
  rw [approach,placed_sq]
  simp [distSq,add_comm,circle]

theorem approach_y (L s : ℝ) : approach L 0 s = (0,1,0) := by
  simp [approach,place,a,b,slope]

theorem approach_z (L s : ℝ) : approach L 1 s = (0,0,1) := by
  simp [approach,place,a,b,slope]

theorem slope_end (hL : 0 < L) (e : ℝ) : slope L 2 (e*L) = e := by
  simp [slope,mul_div_cancel_right₀ _ hL.ne']

theorem diagonal (hL : 0 < L) (he : Sign e) :
    approach L 2 (e*L) = (-e / Real.sqrt 3,-1 / Real.sqrt 3,-1 / Real.sqrt 3) := by
  have hh : den e = Real.sqrt 3 := by rw [den,he.sq]; norm_num
  rw [approach,slope_end hL]
  simp only [place,a,b,cs,sn,hh,mul_zero,sub_zero,add_zero]
  have h : (Real.sqrt 2)⁻¹ * -(Real.sqrt 2 / Real.sqrt 3) = -1 / Real.sqrt 3 := by
    field_simp
  simp [h,neg_div]

theorem pole_formula (L c : ℝ) (i : Fin 3) (s : ℝ) :
    front L i s (seat c (offset L i) 0) = origin s + offset L i • approach L i s := by
  ext <;> simp [front,seat,origin,approach,place,spin] <;> ring

theorem front_affine (L c : ℝ) (i : Fin 3) (s : ℝ) (Q : Plane × ℝ) :
    front L i s (seat c (offset L i) Q) =
      tangentMap L c i s Q + front L i s (seat c (offset L i) 0) := by
  change _ = place i (spin (slope L i s) (seat c 0 Q)) + _
  ext <;> simp [front,seat,place,spin] <;> ring

theorem straight_pole (hL : 0 < L) (he : widthOK L η) (c : ℝ) (i : Fin 3) :
    straight L η c i 0 = (0,-offset L i,0) := by
  simp [straight,seat,revolve,(profile hL he i).pole]

theorem front_germ (hL : 0 < L) (he : widthOK L η) (hc : Sign c) (hs : |s| ≤ L)
    (i : Fin 3) : finger L η c i s =ᶠ[𝓝 0] front L i s ∘ straight L η c i := by
  have h0 : ‖(0:Plane)‖ ≤ rim L := by rw [norm_zero]; exact (rim_pos hL).le
  have hh : ContinuousAt (straight L η c i) 0 :=
    (seat_chart hc (offset L i)).smooth.continuous.continuousAt.comp
      ((profile hL he i).smooth h0).continuousAt
  have hr : ContinuousAt (fun p => radialSq (straight L η c i p)) 0 :=
    (hh.fst.pow 2).add (hh.snd.fst.pow 2)
  have hm : radialSq (straight L η c i 0) < (L/2)^2 := by
    rw [straight_pole hL he]
    simp only [radialSq,offset]
    split <;> nlinarith
  filter_upwards [hr.eventually (gt_mem_nhds hm)] with p hp
  exact travel_front hL hc hs i hp.le

theorem finger_pole (hL : 0 < L) (he : widthOK L η) (hc : Sign c) (hs : |s| ≤ L)
    (i : Fin 3) :
    finger L η c i s 0 = origin s + offset L i • approach L i s := by
  rw [(front_germ hL he hc hs i).self_of_nhds,Function.comp_apply,straight,
    show revolve (shell L η i) (0:Plane) = 0 by simp [revolve,(profile hL he i).pole],
    pole_formula]

theorem finger_deriv (hL : 0 < L) (he : widthOK L η) (hc : Sign c) (hs : |s| ≤ L)
    (i : Fin 3) (v : Plane) :
    fderiv ℝ (finger L η c i s) 0 v = tangentMap L c i s (v,0) := by
  let m := shell L η i
  let A := tangentMap L c i s
  let X := front L i s (seat c (offset L i) 0)
  have h0 : ‖(0:Plane)‖ ≤ rim L := by rw [norm_zero]; exact (rim_pos hL).le
  have hf : front L i s ∘ straight L η c i =
      fun p => (A ∘ revolve m) p + X :=
    funext fun p => front_affine L c i s (revolve m p)
  have hm := ((profile hL he i).smooth h0).differentiableAt (by simp)
  rw [(front_germ hL he hc hs i).fderiv_eq,hf,((A.hasFDerivAt.comp 0 hm.hasFDerivAt).add_const X).fderiv]
  change A (fderiv ℝ (revolve (shell L η i)) 0 v) = _
  rw [(profile hL he i).pole_deriv]

theorem tangent_cross (L c : ℝ) (i : Fin 3) (s : ℝ) :
    cross (tangentMap L c i s (vec (1,0),0)) (tangentMap L c i s (vec (0,1),0)) =
      c • approach L i s := by
  let z := slope L i s
  change cross (place i (spin z (seat c 0 (vec (1,0),0))))
    (place i (spin z (seat c 0 (vec (0,1),0)))) = c • place i (-sn z,-cs z,0)
  ext <;> simp [cross,place,seat,spin]
  · linear_combination -(sn z * c) * unit i
  · ring
  · ring

theorem finger_normal (hL : 0 < L) (he : widthOK L η) (hc : Sign c) (hs : |s| ≤ L)
    (i : Fin 3) : normal (finger L η c i s) 0 = c • approach L i s := by
  rw [normal,finger_deriv hL he hc hs,finger_deriv hL he hc hs,tangent_cross]

theorem source_positive (L : ℝ) (i : Fin 3) (p : Plane) :
    let u := fderiv ℝ (site L i) p (vec (1,0))
    let v := fderiv ℝ (site L i) p (vec (0,1))
    u 0*v 1-u 1*v 0 = 1 := by
  have hd : fderiv ℝ (site L i) p = turn i := by
    have h := (turn i).hasFDerivAt.comp p
      ((hasFDerivAt_id (𝕜:=ℝ) p).const_add (vec (7*L,0)))
    exact h.fderiv
  rw [hd]
  simp
  linear_combination unit i

end WallSwitch
end
