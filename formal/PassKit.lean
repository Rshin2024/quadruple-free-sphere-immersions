import PassFrame

/-!
# A scale-independent Kit at either end of the switch

The kit has four disks on the one old source. One disk is axial and the
other three use the return sites of the same wall model.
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

def raw (L e : ℝ) (k : WallSwitch.Signs) (j : J) (z : Section) : Y :=
  Fin.cases (motive:=fun _ => Y) (e*(L-z.1),z.2 0,z.2 1)
    (fun i => WallSwitch.travel L (k i) i (e*L) (seed (k i) z)) j

theorem raw_first (L e : ℝ) (k : WallSwitch.Signs) (z : Section) :
    raw L e k 0 z = (e*(L-z.1),z.2 0,z.2 1) := rfl

theorem raw_next (L e : ℝ) (k : WallSwitch.Signs) (i : Fin 3) (z : Section) :
    raw L e k i.succ z = WallSwitch.travel L (k i) i (e*L) (seed (k i) z) := rfl

theorem raw_chart (L : ℝ) (ha : Sign e) (hk : WallSwitch.Good k) (j : J) :
    WallSwitch.Chart (raw L e k j) := by
  cases j using Fin.cases with
  | zero =>
    refine WallSwitch.Chart.of_inverse (r:=fun X => (L - e*X.1,WallSwitch.transverse X)) ?_ ?_ ?_
    · change ContDiff ℝ ∞ (fun z : Section => (e*(L-z.1),z.2 0,z.2 1))
      exact (contDiff_const.mul (contDiff_const.sub contDiff_fst)).prodMk
        ((((EuclideanSpace.proj (0:Fin 2) (𝕜:=ℝ)).contDiff).comp contDiff_snd).prodMk
          ((EuclideanSpace.proj (1:Fin 2) (𝕜:=ℝ)).contDiff.comp contDiff_snd))
    · exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
        WallSwitch.transverse.contDiff
    · intro z
      change (L - e*(e*(L-z.1)),WallSwitch.vec (z.2 0,z.2 1)) = z
      simp [ha.mul]
  | succ i => exact (WallSwitch.travel_chart (k i) L (e*L) i).comp (seed_chart (hk i))

theorem raw_straight (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k) (j : J)
    (hq : |z.1| < L/10) (hu : ‖z.2‖ < L/10) :
    raw L e k j z = WallSwitch.rel L e (port L ha hk j z) := by
  change _ = WallSwitch.rel L e (portFun L e k j z)
  cases j using Fin.cases with
  | zero => simp [raw_first,port_first,WallSwitch.rel,WallSwitch.framed,mul_sub,← sub_eq_add_neg]
  | succ i =>
    have h : WallSwitch.radialSq (seed (k i) z) ≤ (L/2)^2 := by
      have hq' := sq_le_sq.mpr (hq.le.trans (le_abs_self _))
      have hu' := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hu
      have h' := seed_sq (hk i) z
      unfold normSq at h'
      unfold WallSwitch.radialSq
      nlinarith only [h',hu',hq',sq_nonneg (seed (k i) z).2.2,sq_nonneg L]
    rw [raw_next,port_relative ha,WallSwitch.travel_front hL (hk i) (WallSwitch.stage_end hL ha).bound i h]

def room (C : Ambient) (L : ℝ) (ha : Sign e) : Ambient where
  toWorld := C.toWorld ∘ WallSwitch.rel L e
  toLocal := WallSwitch.unrel L e ∘ C.toLocal
  smooth := C.smooth.comp (by unfold WallSwitch.rel WallSwitch.framed;fun_prop)
  inverse_smooth := ContDiff.comp (f:=C.toLocal) (g:=WallSwitch.unrel L e)
    (by unfold WallSwitch.unrel;fun_prop) C.inverse_smooth
  left := fun X => by simp only [comp_apply,C.left _,WallSwitch.rel_left L ha X]
  right := fun X => by simp only [comp_apply,WallSwitch.rel_right L ha (C.toLocal X),C.right X]

def slot (L : ℝ) (j : J) : P → P :=
  Fin.cases (motive:=fun _ => P → P) id (WallSwitch.site L) j

def stop (L : ℝ) (j : J) : ℝ := if j = 0 then L else 7*L

def seam (L : ℝ) : Width := fun _ => L/10

def kit (C : Ambient) (x : S) (L : ℝ) (ha : Sign e) (k : WallSwitch.Signs) : Kit where
  foot j := WallSwitch.patch x ∘ slot L j
  tube j := C.toWorld ∘ raw L e k j
  room := room C L ha
  stop := stop L
  rim _ := WallSwitch.rim L

theorem kit_center (C : Ambient) (x : S) (L : ℝ) (ha : Sign e) (k : WallSwitch.Signs) :
    (kit C x L ha k).center = C.toWorld (WallSwitch.origin (e*L)) := by
  change C.toWorld (WallSwitch.rel L e 0) = _
  simp [WallSwitch.rel,WallSwitch.framed,WallSwitch.origin]

theorem center_normal (H : Wall f x u C L) (ha : Sign e) (k : WallSwitch.Signs) :
    (kit C x L ha k).center = f x + (e*L) • WallSwitch.normal (WallSwitch.branch f x) 0 := by
  rw [kit_center]
  exact (H.segment (WallSwitch.stage_end H.positive ha).bound).1

theorem straight (C : Ambient) (x : S) (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) (hq : |z.1| < L/10) (hu : ‖z.2‖ < L/10) :
    (kit C x L ha k).tube j z = (kit C x L ha k).room.toWorld (port L ha hk j z) :=
  congrArg C.toWorld (raw_straight hL ha hk j hq hu)

theorem stop_first (L : ℝ) : stop L 0 = L := if_pos rfl

theorem stop_next (L : ℝ) (i : Fin 3) : stop L i.succ = 7*L := if_neg (Fin.succ_ne_zero i)

theorem slot_first (L : ℝ) (p : P) : slot L 0 p = p := rfl

theorem slot_next (L : ℝ) (i : Fin 3) (p : P) : slot L i.succ p = WallSwitch.site L i p := rfl

theorem slot_chart (L : ℝ) (j : J) : WallSwitch.Chart (slot L j) := by
  cases j using Fin.cases with
  | zero => exact WallSwitch.Chart.of_inverse (r:=id) contDiff_id contDiff_id (fun _ => rfl)
  | succ i => exact WallSwitch.site_chart L i

theorem slot_bound (hL : 0 < L) (hp : ‖p‖ ≤ WallSwitch.rim L) (j : J) :
    ‖slot L j p‖ ≤ 8*L := by
  cases j using Fin.cases with
  | zero => exact hp.trans (by unfold WallSwitch.rim; linarith)
  | succ i =>
    exact (WallSwitch.site_bounds hL (i:=i) (p:=WallSwitch.site L i p)
      (by rwa [WallSwitch.locate_site])).2

theorem raw_base (hL : 0 < L) (e : ℝ) (hk : WallSwitch.Good k)
    (j : J) (hp : ‖p‖ ≤ WallSwitch.rim L) :
    raw L e k j (stop L j,p) = WallSwitch.wall (slot L j p) := by
  cases j using Fin.cases with
  | zero =>
    rw [raw_first,stop_first,slot_first]
    simp only [sub_self,mul_zero]
    rfl
  | succ i =>
    have hu : |k i * p 0| ≤ L/5 := by
      rw [(hk i).abs]
      exact (WallSwitch.abs_plane p).1.trans (hp.trans (by unfold WallSwitch.rim;linarith))
    rw [raw_next,stop_next,slot_next,seed,WallSwitch.travel,
      WallSwitch.route_last hL (hk i) hu ⟨by linarith,le_rfl⟩,(hk i).mul,sub_self,mul_zero,
      WallSwitch.site_wall]

theorem kit_base (H : Wall f x u C L) (ha : Sign e) (hk : WallSwitch.Good k)
    (j : J) (hp : ‖p‖ ≤ WallSwitch.rim L) :
    let K := kit C x L ha k
    K.tube j (K.stop j,p) = f (K.foot j p) := by
  change C.toWorld (raw L e k j (stop L j,p)) = f (WallSwitch.patch x (slot L j p))
  rw [raw_base H.positive e hk j hp,H.chart (by linarith [H.positive,slot_bound H.positive hp j])]

end SphereQ.Attachments.Pass
end
