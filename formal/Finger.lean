import FingerExtract
import SphereClassification

/-!
# A marked triple with an arbitrary exit

The fourth disk starts at a marked triple of a stationary immersion.
No genericity of its exit direction is required. Every choice of the
three signs is available. During the local extraction all source points
outside the reserved ball remain fixed. The outgoing background lies
in the original class. The filled solid and rim assumptions are listed
in FingerData.lean.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Represents)
open SphereQ.Convert (Realization site outgoing kit)

variable {u : U} {f : SphereQ.Map} {x : Classes u}
namespace Data
variable (K : Data u f)

theorem once_tilt (h : Round K) :
    ∃ (F : Movie) (t : ℝ) (A : World →L[ℝ] Levels),
      Once u F t (K.tube 0) K.four A K.exterior K.reserve ∧
        F 0 = K.bubble ∧ FixedJoin u K.supportᶜ (F 1) f ∧
        (∀ s z, z ∉ K.support → F s z = f z) ∧
        ∃ τ, GP.Safe K.move τ ∧ F = GP.tilted K.move τ ∧ t = GP.clock τ (1/2,K.tube 0) := by
  have hc := K.move_crossing
  obtain ⟨b,B,_,hs,hi,hd⟩ := hc.tilt K.move_regular (P:=fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨A,hA⟩ := hc.ordinary K.move_regular hs hi hd
  let F := GP.tilted K.move b
  have h0 : F 0 = K.bubble := (hs.tilted_off (t:=0) (by simp)).trans K.move_start
  have h1 : F 1 = released K := (hs.tilted_off (t:=1) (by simp)).trans K.move_end
  have he : ∀ t x, x ∈ K.exterior → F t x = K.bubble x :=
    fun t z hz => K.exterior_fixed h (GP.oldTime K.move b z t) hz
  refine ⟨F,_,A,⟨hs.regular K.move_regular,?_,hA,(hc.shifted hs).1,hc.single K.move_regular hs,
    K.toShape.reserve_pos,?_,?_⟩,h0,by rw [h1];exact withdrawal_fixed K,?_,b,hs,rfl,rfl⟩
  · intro t z
    exact K.toShape.cross_film.inside K (GP.oldTime K.move b z t) z
  · intro t z hz
    rw [he _ _ hz,h0]
  · intro t z hz
    rw [he _ _ hz]
    exact not_lt.mpr (show K.reserve^2 ≤ normSq (K.bubble z - K.tube 0) from hz)

  · intro s z hz
    exact K.outside _ _ (K.omits hz)

theorem once (h : Round K) :
    ∃ (F : Movie) (t : ℝ) (A : World →L[ℝ] Levels),
      Once u F t (K.tube 0) K.four A K.exterior K.reserve ∧
        F 0 = K.bubble ∧ FixedJoin u K.supportᶜ (F 1) f ∧
        (∀ s z, z ∉ K.support → F s z = f z) := by
  obtain ⟨F,t,A,ho,h0,h1,hf,_⟩ := K.once_tilt h
  exact ⟨F,t,A,ho,h0,h1,hf⟩

theorem extract (h : Round K) (hu : IsOpen u) (hx : At u K.bubble x) :
    ∃ (F : Movie) (t : ℝ) (A : World →L[ℝ] Levels),
      Once u F t (K.tube 0) K.four A K.exterior K.reserve ∧ F 0 = K.bubble ∧
      ∀ ε : Fin 3 → ℝ, signOK ε → ∃ M : EventModel F t (K.tube 0) K.four A ε,
      ∃ δ > (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ α,
        Realization M u L α ∧ Joined u (F (t+window L)) f ∧
        Represents u (F (t+window L)) (kit (outgoing M L) M.a L α) (Convert.join L) x ∧
        (∀ s ∈ Icc (window L) δ, site M L s ∈ u ∧ site M L s ∉ range (F (t+s)) ∧
          M.InteriorPoint (s,M.ψ (s,pole L))) ∧ window L < δ ∧
        ∀ η, widthOK L η → FixedJoin u K.exterior K.bubble
          ((kit (outgoing M L) M.a L α).apply (F (t+window L)) (Convert.join L) L η) := by
  obtain ⟨F,t,A,hs,h0,h1,_⟩ := K.once h
  refine ⟨F,t,A,hs,h0,fun ε he => ?_⟩
  obtain ⟨M⟩ := hs.event.model hs.regular he
  obtain ⟨δ,hδ,hh⟩ := hs.extract hu M (x:=x) (by rwa [h0])
  refine ⟨M,δ,hδ,?_⟩
  filter_upwards [hh] with L hL
  obtain ⟨α,hα,hj,hr,ha,hl,hf⟩ := hL
  exact ⟨α,hα,hj.trans h1.joined,hr,ha,hl,h0 ▸ hf⟩

end Data

theorem changes_class (K : Data univ f) : ¬Joined univ K.bubble f := by
  intro hj
  obtain ⟨x,hx⟩ := At.exists K.good
  exact cancellation.no_loop separation (K.exchange isOpen_univ hx (hx.transport hj.symm))

theorem marked_minimum (K : Data univ f) : IsLeast (counts K.bubble f) 1 :=
  sharp_count K.bubble_good K.good (changes_class K)

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Data.extract
#print axioms SphereQ.Finger.changes_class
#print axioms SphereQ.Finger.marked_minimum
