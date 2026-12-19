import PlacementClass
import SwitchRealized

/-!
# The four straight ports at a wall-switch endpoint

Each incoming port is an honest linear Euclidean coordinate chart from
the longitudinal and transverse coordinates. It may reverse the angular
orientation, as required by its sign.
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

def seed (c : ℝ) (z : Section) : Y := (c*z.2 0,z.1,z.2 1)

theorem seed_chart (hc : Sign c) : WallSwitch.Chart (seed c) := by
  have h : WallSwitch.Chart (fun z : Section => (z.2,z.1)) :=
    WallSwitch.Chart.of_inverse (r:=fun z => (z.2,z.1))
      (contDiff_snd.prodMk contDiff_fst) (contDiff_snd.prodMk contDiff_fst) (fun _ => rfl)
  have hi : seed c = WallSwitch.seat c 0 ∘ (fun z : Section => (z.2,z.1)) := by
    funext z
    simp [seed,WallSwitch.seat]
  rw [hi]
  exact (WallSwitch.seat_chart hc 0).comp h

theorem seed_sq (hc : Sign c) (z : Section) : normSq (seed c z) = z.1^2 + ‖z.2‖^2 := by
  simp only [seed,normSq,plane_norm,mul_pow,hc.sq]
  ring

def portFun (L e : ℝ) (k : WallSwitch.Signs) (j : J) (z : Section) : Y :=
  Fin.cases (motive:=fun _ => Y) (-z.1,z.2 0,z.2 1)
    (fun i =>
      let R := WallSwitch.spin (WallSwitch.slope L i (e*L)) (seed (k i) z)
      (e*R.1,(WallSwitch.place i R).2)) j

theorem port_first (L e : ℝ) (k : WallSwitch.Signs) (z : Section) :
    portFun L e k 0 z = (-z.1,z.2 0,z.2 1) := rfl

theorem port_next (L e : ℝ) (k : WallSwitch.Signs) (i : Fin 3) (z : Section) :
    portFun L e k i.succ z =
      let R := WallSwitch.spin (WallSwitch.slope L i (e*L)) (seed (k i) z)
      (e*R.1,(WallSwitch.place i R).2) := rfl

def portLinear (L e : ℝ) (k : WallSwitch.Signs) (j : J) : Section →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := portFun L e k j
    map_add' := by
      intro u v
      cases j using Fin.cases with
      | zero => ext <;> simp [port_first,add_comm]
      | succ i => ext <;> simp [port_next,WallSwitch.spin,WallSwitch.place,seed] <;> ring
    map_smul' := by
      intro r u
      cases j using Fin.cases with
      | zero => ext <;> simp [port_first]
      | succ i => ext <;> simp [port_next,WallSwitch.spin,WallSwitch.place,seed] <;> ring }

theorem port_relative (ha : Sign e) (L : ℝ) (k : WallSwitch.Signs) (i : Fin 3) (z : Section) :
    WallSwitch.rel L e (portFun L e k i.succ z) =
      WallSwitch.front L i (e*L) (seed (k i) z) := by
  simp only [WallSwitch.rel,WallSwitch.framed,port_next,ha.mul,WallSwitch.front,
    WallSwitch.place,WallSwitch.spin]
  rw [add_comm]

theorem port_length (ha : Sign e) (hk : WallSwitch.Good k) (L : ℝ) (j : J) (z : Section) :
    normSq (portFun L e k j z) = z.1^2+‖z.2‖^2 := by
  cases j using Fin.cases with
  | zero => simp [port_first,normSq,plane_norm,add_assoc]
  | succ i =>
    have hr (X : Y) : WallSwitch.distSq (e*L) (WallSwitch.rel L e X) = normSq X :=
      WallSwitch.framed_dist ha _ _ _ _
    rw [← hr,port_relative ha,WallSwitch.front_sq]
    exact seed_sq (hk i) z

theorem port_axis (hL : 0 < L) (ha : Sign e) (k : WallSwitch.Signs) (j : J) (q : ℝ) :
    portFun L e k j (q,0) = q • direction j := by
  cases j using Fin.cases with
  | zero => simp [port_first,direction]
  | succ i =>
    rw [port_next]
    fin_cases i
    · simp [WallSwitch.slope,WallSwitch.place,WallSwitch.a,WallSwitch.b,seed,direction]
    · simp [WallSwitch.slope,WallSwitch.place,WallSwitch.a,WallSwitch.b,seed,direction]
    · have hd : WallSwitch.den e = Real.sqrt 3 := by rw [WallSwitch.den,ha.sq]; norm_num
      have h₁ : e*(e / Real.sqrt 3 * q) = q * (1 / Real.sqrt 3) := by
        field_simp
        linear_combination q * ha.sq
      have h₂ : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / Real.sqrt 3 * q) = q * (1 / Real.sqrt 3) := by
        field_simp
      simp [WallSwitch.slope_end hL, WallSwitch.place, WallSwitch.a, WallSwitch.b,
        seed, direction, WallSwitch.spin, WallSwitch.cs, WallSwitch.sn,hd,h₁,h₂]

def port (L : ℝ) (ha : Sign e) (hk : WallSwitch.Good k) (j : J) : Port := by
  let T := portLinear L e k j
  have hi : Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h : normSq (T z) = z.1^2+‖z.2‖^2 := port_length ha hk L j z
    rw [hz] at h
    change (0:ℝ)^2 + 0^2 + 0^2 = z.1^2 + ‖z.2‖^2 at h
    have h1 : z.1^2 = 0 := by linarith [sq_nonneg z.1,sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖^2 = 0 := by linarith
    exact Prod.ext (sq_eq_zero_iff.mp h1) (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  have hd : Module.finrank ℝ Section = Module.finrank ℝ Y := by
    simp [Section,P,Y,Module.finrank_prod]
  have hs : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=T.toLinearMap)).mp hi
  exact (LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv

theorem euclidean (hL : 0 < L) (ha : Sign e) (hk : WallSwitch.Good k) (j : J) :
    Euclidean (direction j) (port L ha hk j) :=
  ⟨port_length ha hk L j,port_axis hL ha k j⟩

end SphereQ.Attachments.Pass
end
