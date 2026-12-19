import PassMatch
import PlacementSigns

/-!
# Orientation of the wall-switch kits

The axis velocity at the foot is calculated by a one-sided derivative
on the last straight interval. A domain rotation at a return has
determinant one. The physical determinant therefore has the sign of
the negative of the geometric finger sign.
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

open Mount (E₀ e₁ e₂)
open WallSwitch (poleSign)
open TestSpheres (det orientation)

theorem slot_positive (L : ℝ) (j : J) :
    let v := fderiv ℝ (slot L j) 0 e₁
    let w := fderiv ℝ (slot L j) 0 e₂
    v 0 * w 1 - v 1 * w 0 = 1 := by
  cases j using Fin.cases with
  | zero =>
    change (fderiv ℝ id (0:P) e₁) 0 * (fderiv ℝ id (0:P) e₂) 1 -
      (fderiv ℝ id (0:P) e₁) 1 * (fderiv ℝ id (0:P) e₂) 0 = 1
    simp [e₁,e₂]
  | succ i => exact WallSwitch.source_positive _ _ _

theorem slot_det (L : ℝ) (j : J) (A : P →L[ℝ] Y) (X : Y) :
    det X (A (fderiv ℝ (slot L j) 0 e₁)) (A (fderiv ℝ (slot L j) 0 e₂)) =
      det X (A e₁) (A e₂) := by
  rw [Mount.det_cross,WallSwitch.cross_det,slot_positive,one_smul,Mount.det_cross]
  rfl

theorem polar_slot (C : Ambient) (x : S) (L : ℝ) (ha : Sign e) (k : WallSwitch.Signs) (j : J) :
    polar ((kit C x L ha k).foot j) 0 =
    polar (WallSwitch.patch x) (slot L j 0) := by
  have hs := WallSwitch.branch_smooth outward_regular x
  have hd : DifferentiableAt ℝ (outward ∘ WallSwitch.patch x) (slot L j 0) :=
    hs.differentiable (by simp) _
  unfold polar
  change det (outward (WallSwitch.patch x (slot L j 0)))
    (fderiv ℝ ((outward ∘ WallSwitch.patch x) ∘ slot L j) 0 e₁)
    (fderiv ℝ ((outward ∘ WallSwitch.patch x) ∘ slot L j) 0 e₂) = _
  rw [fderiv_comp 0 hd ((slot_chart L j).smooth.differentiable (by simp) 0)]
  exact slot_det _ _ _ _

def basePt (L : ℝ) (j : J) := WallSwitch.wall (slot L j 0)
def lastLine (L e : ℝ) (k : WallSwitch.Signs) (j : J) (q : ℝ) :=
  basePt L j + (poleSign e k j * (stop L j - q)) • E₀

theorem core_end (hL : 0 < L) (e : ℝ) (hk : WallSwitch.Good k) (j : J)
    (hq : q ∈ Icc (stop L j - L) (stop L j)) :
    raw L e k j (q,0) = lastLine L e k j q := by
  cases j using Fin.cases with
  | zero =>
    rw [raw_first,lastLine,basePt,slot_first,map_zero,zero_add]
    change (e*(L-q),(0:P) 0,(0:P) 1) = (e*(L-q)) • E₀
    simp [E₀]
  | succ i =>
    rw [raw_axis,WallSwitch.axes,Fin.cases_succ,WallSwitch.core_end hL (hk i) i (e*L)
      (show q ∈ Icc (5*L) (7*L) by rw [stop_next] at hq;exact ⟨by linarith [hq.1],hq.2⟩)]
    rw [lastLine,basePt,slot_next,stop_next,poleSign,Fin.cases_succ]
    change _ = ((0,WallSwitch.site L i 0 0,WallSwitch.site L i 0 1):Y) + (k i*(7*L-q)) • E₀
    simp [E₀]

theorem raw_velocity (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k) (j : J) :
    HasDerivAt (fun q => raw L e k j (q,0)) ((-poleSign e k j) • E₀) (stop L j) := by
  let q := stop L j
  let g := fun s => raw L e k j (s,0)
  have h : ContDiff ℝ ∞ g := (raw_chart L ha hk j).smooth.comp (contDiff_id.prodMk contDiff_const)
  have h' : HasDerivAt (lastLine L e k j) ((-poleSign e k j) • E₀) q := by
    have hd := ((((hasDerivAt_id' q).const_sub q).const_mul (poleSign e k j)).smul_const E₀).const_add
      (basePt L j)
    rw [mul_neg,mul_one] at hd
    exact hd
  have he : EqOn g (lastLine L e k j) (Icc (q-L) q) := fun _ hq => core_end hL e hk j hq
  have hq : q ∈ Icc (q-L) q := right_mem_Icc.mpr (by linarith)
  have hf := (h.differentiable (by simp) q).hasDerivAt
  have hu := (uniqueDiffOn_Icc (by linarith : q-L < q) q hq).eq
    hf.hasFDerivAt.hasFDerivWithinAt (h'.hasFDerivAt.hasFDerivWithinAt.congr he (he hq))
  exact hf.congr_deriv (by simpa using DFunLike.congr_fun hu (1:ℝ))

theorem velocity (C : Ambient) (x : S) (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) :
    (kit C x L ha k).velocity j =
    fderiv ℝ C.toWorld (basePt L j) ((-poleSign e k j) • E₀) := by
  let g := fun q => raw L e k j (q,0)
  have hh : g (stop L j) = basePt L j :=
    raw_base hL e hk j (by rw [norm_zero];exact (WallSwitch.rim_pos hL).le)
  have hc := (C.smooth.differentiable (by simp) (g (stop L j))).hasFDerivAt
  have hv := (hc.comp_hasDerivAt (stop L j) (f:=g) (raw_velocity hL ha hk j)).deriv
  rw [hh] at hv
  exact hv

theorem pressure_eq (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k) (j : J) :
    let K := kit C x L ha k
    pressure f (K.foot j) 0 (K.velocity j) =
      Mount.volume (fderiv ℝ C.toWorld (basePt L j)) * (-poleSign e k j) := by
  let K := kit C x L ha k
  let Φ := C.toWorld ∘ ⇑WallSwitch.wall
  have he : f ∘ K.foot j =ᶠ[𝓝 0] Φ ∘ slot L j := by
    filter_upwards [ball_mem_nhds (0:P) (WallSwitch.rim_pos H.positive)] with p hp
    exact H.chart ((slot_bound H.positive (mem_ball_zero_iff.mp hp).le j).trans (by linarith [H.positive]))
  have hs : ContDiff ℝ ∞ Φ := C.smooth.comp WallSwitch.wall.contDiff
  let A := fderiv ℝ C.toWorld (basePt L j)
  change pressure f (K.foot j) 0 (K.velocity j) = _
  rw [pressure,he.fderiv_eq,fderiv_comp _ (hs.differentiable (by simp) _)
    ((slot_chart L j).smooth.differentiable (by simp) _)]
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [slot_det,velocity C x H.positive ha hk]
  unfold Φ
  rw [fderiv_comp _ (C.smooth.differentiable (by simp) _) WallSwitch.wall.differentiableAt,
    WallSwitch.wall.fderiv]
  change det (A ((-poleSign e k j) • E₀)) (A Mount.E₁) (A Mount.E₂) = _
  rw [Mount.det_map]
  simp [det,E₀,Mount.E₁,Mount.E₂,A]

end SphereQ.Attachments.Pass
end
