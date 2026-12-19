import LoopPost

/-!
# An even realization of the canonical pulse

Realize a tangent half-turn by a genuine generic eversion. Follow it
with the negative of the same path. The two halves have identical
event counts. A moving rigid rotation in the target adjusts the lift,
creating the canonical based quaternion loop without changing those
counts.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


def ofQuat (q : QuaternionPath) : Family := fromPath (fun t x => spin (q t x))

def EvenRealization (A : Family) : Prop :=
  ∃ (F : Movie) (n : ℕ), Leg F outward outward n ∧ n%2 = 0 ∧ Rel A (slopes F)

theorem ofQuat_field {q : QuaternionPath} (hs : ContMDiff Scene 𝓘(ℝ,W) ∞ (uncurry q))
    (hn : ∀ t x, q t x ≠ 0) : Field (ofQuat q) := by
  refine ⟨from_smooth (spin_smooth.contMDiff.comp hs),fun t => from_mono ?_⟩
  intro x v _ hv
  exact spin_injective _ (hn _ _) (hv.trans (map_zero _).symm)

theorem deriv_out : derivative outward = fun x => mvfderiv (𝓡 2) unit x := by
  have he : ⇑vector ∘ outward = unit := funext fun _ => vec_coord _
  funext x
  rw [derivative,he]

theorem deriv_in : derivative inward = fun x => -mvfderiv (𝓡 2) unit x := by
  have he : ⇑vector ∘ inward = -unit := by
    funext x
    exact (map_neg vector (outward x)).trans (congrArg Neg.neg (vec_coord _))
  funext x
  rw [derivative,he,mvfderiv_neg]

theorem half_start : ofQuat halfSpin 0 = derivative outward := by
  rw [deriv_out]
  funext x
  change (spin (halfSpin 0 x)).comp (mvfderiv (𝓡 2) unit x) = _
  rw [qt_half_start,spin_identity,ContinuousLinearMap.id_comp]

theorem half_mid : ofQuat halfSpin (1/2) = derivative inward := by
  rw [deriv_in]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact qt_half_mid x _ (unit_tangent x v)

theorem half_flip (t : ℝ) :
    ofQuat halfSpin (t+1/2) = post minus (ofQuat halfSpin) t := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact qt_half_turn t x _ (unit_tangent x v)

def firstLeg : Family := part (ofQuat halfSpin) 0 (1/2)

theorem first_realization :
    ∃ (F : Movie) (m : ℕ), Leg F outward inward m ∧ Rel firstLeg (slopes F) := by
  have hs : ContMDiff Scene 𝓘(ℝ,W) ∞
      (uncurry (fun t => halfSpin ((1-t)*0+t*(1/2)))) := by
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (1-t)*0+t*(1/2)) := by fun_prop
    have ht : ContMDiff Scene Scene ∞ (fun z : ℝ × S => ((1-z.1)*0+z.1*(1/2),z.2)) :=
      (hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hh := qt_half_smooth.comp ht
    exact hh
  have h : Field firstLeg := ofQuat_field (q:=fun t => halfSpin ((1-t)*0+t*(1/2))) hs (fun _ x => qt_half_ne _ x)
  have h0 : firstLeg 0 = derivative outward := by simp [firstLeg,part,half_start]
  have h1 : firstLeg 1 = derivative inward := by simpa [firstLeg,part] using half_mid
  obtain ⟨F,hF,hf,ht,hR⟩ := realize_generic e.property ne.property h h0 h1
  exact ⟨F,_,⟨hF,hf,e.property.free,ne.property.free,ht,rfl⟩,hR⟩

theorem doubled : EvenRealization (ofQuat halfSpin) := by
  obtain ⟨F,m,hf,h⟩ := first_realization
  have hn := negative hf
  have hp : Rel (part (ofQuat halfSpin) (1/2) 1) (slopes (acted minus F)) := by
    have he : part (ofQuat halfSpin) (1/2) 1 = post minus firstLeg := by
      funext t
      rw [part,show (1-t)*(1/2)+t*1 = (1-t)*0+t*(1/2)+1/2 by ring,half_flip]
      rfl
    rw [he,slopes_acted hf.reg]
    exact h.post contDiff_const minus_inj
  have he := hf.concatenate hn h hp
  unfold firstLeg at he
  rw [paste_parts] at he
  have hs := ofQuat_field qt_half_smooth qt_half_ne
  exact ⟨_,_,hf.double hn,by omega,
    (hs.retime (break_smooth _) (break_start _) (break_end _)).trans he⟩

theorem atom_even (u : S) : EvenRealization (ofQuat (atom u)) := by
  let R := fun t => spin (halfSpin t u)
  have hs : ContDiff ℝ ∞ R := spin_smooth.comp
    ((qt_half_smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff)
  have hi (t) : Injective (R t) := spin_injective _ (qt_half_ne t u)
  have h0 : R 0 = ContinuousLinearMap.id ℝ V := by
    change spin (halfSpin 0 u) = _
    rw [qt_half_start,spin_identity]
  have h1 : R 1 = ContinuousLinearMap.id ℝ V := by
    change spin (halfSpin 1 u) = _
    rw [qt_half_end,spin_neg,spin_identity]
  have he : ofQuat (atom u) = post R (ofQuat halfSpin) := by
    funext t x
    change (spin (atom u t x)).comp (mvfderiv (𝓡 2) unit x) = _
    rw [qt_atom_action]
    rfl
  obtain ⟨F,n,hf,hn,hr⟩ := doubled
  obtain ⟨G,hg,hg'⟩ := hf.act_based hr hs hi h0 h1
  rw [he]
  exact ⟨G,n,hg,hn,hg'⟩

end SphereQ.Loops
end
#print axioms SphereQ.Loops.atom_even
