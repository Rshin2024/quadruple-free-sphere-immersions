import LoopRealize

/-!
# Relative h-principle for comparing two regular movies

The interpolation in the base values is independent of the prescribed
square of formal derivatives. A pause near each of the four edges makes
the formal solution holonomic there. The relative theorem then fixes
those four edges.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops

variable {A B C : Family} {H : Params → Fibre} {F G : Movie}

structure Deformation (F G : Movie) (J : Params → Map) : Prop where
  smooth : ContMDiff Box 𝓘(ℝ,Y) ∞ (uncurry J)
  rank : ∀ z, Imm (J z)
  left : ∀ t, J (0,t) = F t
  right : ∀ t, J (1,t) = G t
  start : ∀ s, J (s,0) = F 0
  finish : ∀ s, J (s,1) = F 1

def Equivalent (F G : Movie) : Prop := ∃ J, Deformation F G J

def carrier (F G : Movie) (z : Params × S) : V :=
  (1-z.1.1) • vector (F z.1.2 z.2) + z.1.1 • vector (G z.1.2 z.2)

theorem carrier_smooth (hf : Smooth F) (hg : Smooth G) : ContMDiff Box 𝓘(ℝ,V) ∞ (carrier F G) := by
  have hs : ContMDiff Box 𝓘(ℝ,ℝ) ∞ (fun z : Params × S => z.1.1) := contMDiff_fst.comp contMDiff_fst
  have ht : ContMDiff Box Scene ∞ (fun z : Params × S => (z.1.2,z.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  exact ((contMDiff_const.sub hs).smul ((vector.contMDiff.comp hf).comp ht)).add
    (hs.smul ((vector.contMDiff.comp hg).comp ht))

def boxFormal (hf : Smooth F) (hg : Smooth G) (h : SquareOf (slopes F) (slopes G) H) :
    JetSquare :=
  { familyJoin (carrier_smooth hf hg)
      (⟨fun z => packet (H z.1) z.2,fun _ => rfl,h.reg⟩ :
        FamilyOneJetEuclSec (𝓡 2) S V Square Params) with
    is_sol' := fun z x => h.inj z x }

def bendTime (z : Params) : Params := (smoothStep z.1,smoothStep z.2)

theorem bend_smooth : ContMDiff Square Square ∞ bendTime :=
  (smoothStep.smooth.contMDiff.comp contMDiff_fst).prodMk
    (smoothStep.smooth.contMDiff.comp contMDiff_snd)

def timed (S : JetSquare) : JetSquare := S.reindex ⟨bendTime,bend_smooth⟩

def frameSet : Set Params := (({0,1}:Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0,1}:Set ℝ))

theorem frame_closed : IsClosed (frameSet ×ˢ (univ:Set S)) := by
  have h : IsClosed ({0,1}:Set ℝ) := Set.Finite.isClosed (by simp)
  exact ((h.prod isClosed_univ).union (isClosed_univ.prod h)).prod isClosed_univ

theorem pause_near :
    ∀ᶠ z in 𝓝ˢ (frameSet ×ˢ (univ:Set S)), bendTime z.1 ∈ frameSet := by
  let V := Iio (1/4:ℝ) ∪ Ioi (3/4)
  let U := ((V ×ˢ (univ:Set ℝ)) ∪ ((univ:Set ℝ) ×ˢ V)) ×ˢ (univ:Set S)
  have ho : IsOpen V := isOpen_Iio.union isOpen_Ioi
  have hv : ({0,1}:Set ℝ) ⊆ V := by
    rintro s (rfl|hs)
    · exact Or.inl (by norm_num : (0:ℝ)<1/4)
    rw [mem_singleton_iff.mp hs]
    exact Or.inr (by norm_num : (3:ℝ)/4<1)
  have hm : U ∈ 𝓝ˢ (frameSet ×ˢ (univ:Set S)) := by
    apply (((ho.prod isOpen_univ).union (isOpen_univ.prod ho)).prod isOpen_univ).mem_nhdsSet.mpr
    rintro ⟨⟨s,t⟩,x⟩ ⟨(hs|ht),_⟩
    · exact ⟨Or.inl ⟨hv hs.1,mem_univ _⟩,mem_univ _⟩
    · exact ⟨Or.inr ⟨mem_univ _,hv ht.2⟩,mem_univ _⟩
  have hfix (s : ℝ) (h : s ∈ V) : smoothStep s ∈ ({0,1}:Set ℝ) := by
    rcases h with h|h
    · rw [smoothStep.of_lt h];simp
    rw [smoothStep.of_gt h];simp
  filter_upwards [hm] with z hz
  rcases hz.1 with hs|ht
  · exact Or.inl ⟨hfix _ hs.1,mem_univ _⟩
  · exact Or.inr ⟨mem_univ _,hfix _ ht.2⟩

theorem carrier_equal (F G : Movie) (t : ℝ) (h : F t = G t) (s : ℝ) (x : S) :
    carrier F G ((s,t),x) = vector (F t x) := by
  simp only [carrier,h,← add_smul,sub_add_cancel,one_smul]

theorem boundary_deriv (h : SquareOf (slopes F) (slopes G) H)
    (h0 : F 0 = G 0) (h1 : F 1 = G 1) (z : Params) (hz : z ∈ frameSet) (x : S) :
    mvfderiv (𝓡 2) (fun y => carrier F G (z,y)) x = H z x := by
  obtain ⟨s,t⟩ := z
  rcases hz with ⟨hs,_⟩|⟨_,ht⟩
  · change s ∈ ({0,1}:Set ℝ) at hs
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl
    · simp only [carrier,sub_zero,one_smul,zero_smul,add_zero,h.left];rfl
    · simp only [carrier,sub_self,one_smul,zero_smul,zero_add,h.right];rfl
  change t ∈ ({0,1}:Set ℝ) at ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl
  · simp only [carrier_equal F G _ h0,h.start];rfl
  · simp only [carrier_equal F G _ h1,h.finish];rfl

theorem relative_square (hf : Regular F) (hg : Regular G)
    (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h : Rel (slopes F) (slopes G)) :
    Equivalent (F ∘ smoothStep) (G ∘ smoothStep) := by
  obtain ⟨H,h⟩ := h
  let P₀ := timed (boxFormal hf.1 hg.1 h)
  have hdim : Module.finrank ℝ P < Module.finrank ℝ V := by simp [P,V]
  have ha := immersionRel_satisfiesHPrincipleWith (𝓡 2) S 𝓘(ℝ,V) V Square Params
    (ε:=fun _ => 1) hdim frame_closed (fun _ => zero_lt_one) continuous_const
  have hh : ∀ᶠ z in 𝓝ˢ (frameSet ×ˢ (univ:Set S)),
      (P₀ z.1).toOneJetSec.IsHolonomicAt z.2 := by
    filter_upwards [pause_near] with z hz
    exact boundary_deriv h h0 h1 (bendTime z.1) hz z.2
  obtain ⟨J,hJ,he,_,hR⟩ := ha.bs P₀ hh
  have hb (z : Params) (hz : z ∈ frameSet) (x : S) :
      J z x = carrier F G (bendTime z,x) :=
    he.forall_mem principal_le_nhdsSet (z,x) ⟨hz,mem_univ _⟩
  have hi (z : Params) : Immersion (𝓡 2) 𝓘(ℝ,V) (J z) ∞ :=
    ⟨hJ.uncurry_left Square (𝓡 2) 𝓘(ℝ,V) z,hR z⟩
  refine ⟨fun z => coordinates ∘ J z,coordinates.contMDiff.comp hJ,
    fun z => immersion_to_coords _ (hi z),?_,?_,?_,?_⟩
  · intro t;funext x
    simp [hb (0,t) (Or.inl ⟨by simp,mem_univ _⟩),bendTime,smoothStep.zero,carrier]
  · intro t;funext x
    simp [hb (1,t) (Or.inl ⟨by simp,mem_univ _⟩),bendTime,smoothStep.one,carrier]
  · intro s;funext x
    simp [hb (s,0) (Or.inr ⟨mem_univ _,by simp⟩),bendTime,smoothStep.zero,
      carrier_equal F G _ h0]
  · intro s;funext x
    simp [hb (s,1) (Or.inr ⟨mem_univ _,by simp⟩),bendTime,smoothStep.one,
      carrier_equal F G _ h1]

end SphereQ.Loops
end
#print axioms SphereQ.Loops.relative_square
