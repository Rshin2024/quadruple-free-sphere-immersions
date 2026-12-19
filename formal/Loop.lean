import LoopClose
import Morin

/-!
# Evenness of the event count of a based loop

The tangent field of a regular loop is deformed to rotations, lifted
to quaternions and closed by a moving ambient rotation. Pulse induction
gives an even immersed representative of this formal loop. The relative
parametric immersion theorem supplies an actual square of immersions.
The boundary parity theorem then counts events on the original loop.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


variable {F : Movie}

/-- Every regular loop at the round inclusion has an even representative
in its regular homotopy class relative to the two ends. -/
theorem even_representative (hp : PulseInduction) (hf : Regular F)
    (h0 : F 0 = outward) (h1 : F 1 = outward) :
    ∃ (G : Movie) (n : ℕ), Leg G outward outward n ∧ n%2 = 0 ∧ Equivalent F G := by
  let R := fun t => rotations (F t)
  have hs : ContMDiff Scene 𝓘(ℝ,Mat) ∞ (uncurry R) := rotations_smooth hf
  have hr (t) (x) : Rot (R t x) := rotation_rot (hf.2 _) x
  have he (x) : R 0 x = ContinuousLinearMap.id ℝ V := by rw [show R 0 = rotations outward by
    unfold R;rw [h0],rotations_out]
  obtain ⟨q,hq,hu,hspin⟩ := lift_rotations hs hr he
  have hstart (x) : spin (q 0 x) = ContinuousLinearMap.id ℝ V := by
    rw [hspin,Real.smoothTransition.zero,he]
  have hfinish (x) : spin (q 1 x) = ContinuousLinearMap.id ℝ V := by
    rw [hspin,Real.smoothTransition.one]
    unfold R;rw [h1,rotations_out]
  have rot : Rel (slopes F) (fromPath R) := to_rotations hf h0 h1
  have lift : Rel (slopes F) (ofQuat q) := by
    have h : ofQuat q = fromPath R ∘ Real.smoothTransition := by
      unfold ofQuat
      rw [show (fun t x => spin (q t x)) = (fun t => R (Real.smoothTransition t))
        from funext fun t => funext (hspin t)]
      rfl
    rw [h]
    exact rot.trans (rot.target.retime Real.smoothTransition.contDiff
      Real.smoothTransition.zero Real.smoothTransition.one)
  obtain ⟨G,n,hg,hn,hr'⟩ := lifted_even hp hq hu hstart hfinish
  exact ⟨G,n,hg,hn,realized_equiv hf hg.reg (h0.trans hg.start.symm)
    (h1.trans hg.finish.symm) (lift.trans hr')⟩

theorem based_even (hp : PulseInduction) (hs : SquareParity)
    (hf : Regular F) (ht : TransverseOn F 0 1) (h0 : F 0 = outward) (h1 : F 1 = outward) :
    (times F 0 1).ncard % 2 = 0 := by
  obtain ⟨G,n,hg,hn,he⟩ := even_representative hp hf h0 h1
  have hh := hs hf hg.reg ht hg.generic (by rw [h0];exact e.property.free)
    (by rw [h1];exact e.property.free) he
  rw [hh,hg.count]
  exact hn

theorem no_one (hp : PulseInduction) (hs : SquareParity) :
    1 ∉ counts outward outward := by
  rintro ⟨F,hf,ht,h0,h1,hc⟩
  have h := based_even hp hs hf ht h0 h1
  rw [hc] at h
  norm_num at h

theorem separation (hc : Cancellation) (hp : PulseInduction) (hs : SquareParity) :
    Separation :=
  Morin.reduce_separation hc (no_one hp hs)

end SphereQ.Loops
end
#print axioms SphereQ.Loops.based_even
#print axioms SphereQ.Loops.separation
