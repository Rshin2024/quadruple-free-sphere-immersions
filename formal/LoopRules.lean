import LoopGenerate

/-!
# Every based spin pulse has an even immersed representative
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


variable {A B : Family} {q r : QuaternionPath}

theorem Rel.reverse (h : Rel A B) :
    Rel (fun t => A (1-t)) (fun t => B (1-t)) := by
  obtain ⟨H,hH⟩ := h
  have hs : ContMDiff Square Square ∞ (fun z : Params => (z.1,1-z.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  refine ⟨_,smooth₂_comp hH.reg hs,fun _ => hH.inj _,fun _ => hH.left _,fun _ => hH.right _,?_,?_⟩
  · intro s;simpa using hH.finish s
  · intro s;simpa using hH.start s

theorem EvenRealization.change (h : EvenRealization A) (hr : Rel A B) : EvenRealization B := by
  obtain ⟨F,n,hF,hn,he⟩ := h
  exact ⟨F,n,hF,hn,hr.symm.trans he⟩

theorem EvenRealization.reverse (h : EvenRealization A) :
    EvenRealization (fun t => A (1-t)) := by
  obtain ⟨F,n,hF,hn,he⟩ := h
  exact ⟨_,n,hF.backward,hn,he.reverse⟩

theorem EvenRealization.split {a : ℝ} (h : Field A)
    (h₀ : EvenRealization (part A 0 a)) (h₁ : EvenRealization (part A a 1)) :
    EvenRealization A := by
  obtain ⟨F,n,hF,hn,he⟩ := h₀
  obtain ⟨G,m,hG,hm,hg⟩ := h₁
  have ht := hF.concatenate hG he hg
  rw [paste_parts] at ht
  exact ⟨_,_,hF.double hG,by omega,(h.retime (break_smooth a) (break_start a) (break_end a)).trans ht⟩

theorem still_even : EvenRealization (ofQuat still) := by
  let F : Movie := fun _ => outward
  have hr : Regular F := ⟨outward_regular.1.comp contMDiff_snd,fun _ => outward_regular⟩
  have hz : times F 0 1 = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => h.2 e.property.free)
  have hf : Leg F outward outward 0 :=
    ⟨hr,⟨fun _ _ => rfl,fun _ _ => rfl⟩,e.property.free,e.property.free,
      fun _ h => (h.2 e.property.free).elim,by rw [hz,ncard_empty]⟩
  have he : ofQuat still = slopes F := by
    funext t x
    change (spin identitySpin).comp (mvfderiv (𝓡 2) unit x) = derivative outward x
    rw [spin_identity,deriv_out,ContinuousLinearMap.id_comp]
  rw [he]
  exact ⟨F,0,hf,rfl,(actual hr).refl⟩

theorem Linked.rel (h : Linked q r) (hq : QuaternionLoop q) :
    Rel (ofQuat q) (ofQuat r) := by
  obtain ⟨J,hJ,hn,h₁,h₂,h₃,h₄⟩ := h
  apply Rel.matrices (spin_smooth.contMDiff.comp hJ)
  · intro z x v _ he
    exact spin_injective (J (z,x)) (hn _) (he.trans (map_zero _).symm)
  · intro t;simp only [comp_apply,h₁];rfl
  · intro t;simp only [comp_apply,h₂];rfl
  · intro s;unfold ofQuat fromPath;simp only [comp_apply,h₃,hq.start]
  · intro s;unfold ofQuat fromPath;simp only [comp_apply,h₄,hq.finish]

theorem pulse_rules : PulseRules (fun q => EvenRealization (ofQuat q)) := by
  refine ⟨still_even,atom_even,fun {_} _ h => h.reverse,fun {_ _} hq _ h he => he.change (h.rel hq),
    ?_⟩
  intro q hq a _ _ hl hr
  exact EvenRealization.split (a:=a) (ofQuat_field hq.smooth hq.nonzero) hl hr

theorem pulse_even (h : PulseInduction) (hq : QuaternionLoop q) :
    EvenRealization (ofQuat q) := h _ pulse_rules _ hq

end SphereQ.Loops
end
#print axioms SphereQ.Loops.pulse_even
