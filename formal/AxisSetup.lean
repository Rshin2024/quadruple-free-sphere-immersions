import MotionPuncture
import FootPath
import Sleeve

/-! # The normalized geometry at the two ends of the transport -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Feet)
open Sleeves (Straight)
open WallSwitch (Ambient)
open Route (Curves Sites Station)

structure Setup (u : U) (f : Map) (K : Kit) (g : Map) (N : Kit) (F : Movie)
    (Q : ℝ → Ambient) (a : Feet) (r : ℝ) : Prop where
  initial : Valid u f K
  terminal : Valid u g N
  start_stop : ∀ i, K.stop i = 1
  end_stop : ∀ i, N.stop i = 1
  rooms : Chambers u f K g N F Q
  feet : FootPath K N a r

def origin (Q : ℝ → Ambient) (t : ℝ) := (Q t).toWorld 0
def ray (Q : ℝ → Ambient) (i : J) (t q : ℝ) :=
  (Q t).toWorld (q • direction i)
def sites (a : Feet) : Sites := fun i t => a i t 0
def body (a : Feet) (F : Movie) (i : J) (t : ℝ) (p : P) := F t (a i t p)
def tip (a : Feet) (F : Movie) (i : J) (t : ℝ) := body a F i t 0

variable {u : U} {f g : Map} {K N : Kit} {F : Movie} {Q : ℝ → Ambient}
  {a : Feet} {r t b q : ℝ} {A : Curves}

theorem dir_nonzero (i : J) : direction i ≠ 0 := by
  intro e
  have h := direction_unit i
  rw [e] at h
  norm_num [normSq] at h

theorem dir_injective : Injective direction := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [direction]
    <;> intros <;> linarith [show 0 < Real.sqrt 3 by positivity]

theorem ray_distinct (Q : ℝ → Ambient) (t : ℝ) (v w : Station)
    (he : ray Q v.val.1 t v.val.2 = ray Q w.val.1 t w.val.2) : v = w := by
  have hq := (Q t).forward.inj he
  have hm (q : ℝ) (i : J) : normSq (q • direction i) = q^2 := by
    calc
      _ = q^2 * normSq (direction i) := by
        simp only [normSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
      _ = q^2 := by rw [direction_unit,mul_one]
  have hv := congrArg normSq hq
  change normSq (v.val.2 • direction v.val.1) = normSq (w.val.2 • direction w.val.1) at hv
  rw [hm,hm] at hv
  have eq := (sq_eq_sq₀ v.property.1.le w.property.1.le).mp hv
  change v.val.2 • direction v.val.1 = w.val.2 • direction w.val.1 at hq
  rw [← eq] at hq
  exact Subtype.ext (Prod.ext
    (dir_injective (smul_right_injective Y v.property.1.ne' hq)) eq)

theorem straight_germ {C : Ambient} (he : C.toWorld =ᶠ[𝓝 0] K.room.toWorld)
    (h : Valid u f K) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ i, Straight C (direction i) b (K.tube i) := by
  obtain ⟨r,hr,hs⟩ := h.straight
  choose T hT hh using fun i => hs i
  have hv (i : J) : ∀ᶠ z in 𝓝 (0:Section), C.toWorld (T i z) = K.room.toWorld (T i z) :=
    ((show Tendsto (T i) (𝓝 0) (𝓝 0) by simpa using (T i).continuous.tendsto 0)).eventually he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hv)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with b h1 h2
  intro i
  refine ⟨T i,hT i,fun z hz hp => (hh i z (hz.trans h1.le) (hp.trans h1.le)).trans ?_⟩
  have hsmall : dist z 0 < δ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (hz.trans_lt h2) (hp.trans_lt h2)
  exact (hd hsmall i).symm

theorem straight_smaller {C : Ambient} {v : Y} {B : Section → Y} {r b : ℝ}
    (h : Straight C v r B) (hb : b ≤ r) : Straight C v b B := by
  obtain ⟨T,hT,he⟩ := h
  exact ⟨T,hT,fun _ hz hp => he _ (hz.trans hb) (hp.trans hb)⟩

theorem Setup.origin_smooth (h : Setup u f K g N F Q a r) :
    ContDiff ℝ ∞ (origin Q) :=
  h.rooms.world.comp (f:=fun t => (t,0)) (contDiff_id.prodMk contDiff_const)

theorem Setup.ray_smooth (h : Setup u f K g N F Q a r) (i : J) :
    ContDiff ℝ ∞ (uncurry (ray Q i)) :=
  h.rooms.world.comp (f:=fun z : ℝ × ℝ => (z.1,z.2 • direction i))
    (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const))

theorem Setup.pair (h : Setup u f K g N F Q a r) :
    ∃ s > (0:ℝ), s < 1/3 ∧ ∀ i, Straight (Q 0) (direction i) s (K.tube i) ∧
      Straight (Q 1) (direction i) s (N.tube i) := by
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1/3 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))
  obtain ⟨s,hs,hh,h1,h2⟩ := (hp.and (ht.and
      ((straight_germ h.rooms.start h.initial).and
        (straight_germ h.rooms.finish h.terminal)))).exists
  exact ⟨s,hs,hh,fun i => ⟨h1 i,h2 i⟩⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Setup.pair
