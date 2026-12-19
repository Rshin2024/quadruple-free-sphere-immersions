import LoopRel

/-!
# Realization of an arbitrary formal path

Apply the sphere-eversion project's relative, parametric h-principle.
The whole deformation of tangent maps is retained. The resulting movie
is stationary on the two closed tails, and its derivative is related
to the prescribed path by a smooth square fixed at both time ends.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops

variable {A B C : Family} {H : Params → Fibre} {F G : Movie}

variable {f g : Map}

abbrev JetSpace := OneJetBundle (𝓡 2) S 𝓘(ℝ,V) V
abbrev JetMovie := HtpyFormalSol ImmRel
abbrev JetSquare := FamilyFormalSol Square Params ImmRel

def jetLinear (r : JetSpace) : P →L[ℝ] V := by exact r.2

def record (J : JetSquare) : Params → Fibre := fun z x => J.toFamilyOneJetSec.ϕ z x

theorem record_reg (J : JetSquare) : smooth₂ (record J) :=
  (contMDiff_proj (𝓡 2) S V).comp J.toFamilyOneJetSec.contMDiff

theorem record_mono (J : JetSquare) (p : Params) : mono (record J p) := J.is_sol' p

def base (f g : Map) (z : ℝ × S) : V :=
  (1-z.1) • vector (f z.2) + z.1 • vector (g z.2)

theorem base_smooth (hf : Imm f) (hg : Imm g) : ContMDiff Scene 𝓘(ℝ,V) ∞ (base f g) := by
  have ht : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ S) := contMDiff_fst
  exact ((contMDiff_const.sub ht).smul ((vector.contMDiff.comp hf.1).comp contMDiff_snd)).add
    (ht.smul ((vector.contMDiff.comp hg.1).comp contMDiff_snd))

def formal (hf : Imm f) (hg : Imm g) (h : Field A) : JetMovie :=
  { familyJoin (base_smooth hf hg)
      (⟨fun z => packet (A z.1) z.2,fun _ => rfl,h.reg⟩ :
        FamilyOneJetEuclSec (𝓡 2) S V 𝓘(ℝ,ℝ) ℝ) with
    is_sol' := fun t x => h.inj t x }

def ends : Set (ℝ × S) := (Ioo (0:ℝ) 1)ᶜ ×ˢ univ

theorem ends_closed : IsClosed ends := isOpen_Ioo.isClosed_compl.prod isClosed_univ

theorem fixed_formal (hf : Imm f) (hg : Imm g) (h : Field A)
    (h0 : A 0 = derivative f) (h1 : A 1 = derivative g) :
    ∀ᶠ z : ℝ × S in 𝓝ˢ ends,
      (clocked (formal hf hg h) z.1).toOneJetSec.IsHolonomicAt z.2 := by
  have hm : ((Iio (1/4 : ℝ) ∪ Ioi (3/4)) ×ˢ (univ:Set S)) ∈ 𝓝ˢ ends := by
    apply ((isOpen_Iio.union isOpen_Ioi).prod isOpen_univ).mem_nhdsSet.mpr
    rintro ⟨t,x⟩ ⟨ht,_⟩
    refine ⟨?_,mem_univ _⟩
    rcases lt_or_ge t (1/4) with hh|hh
    · exact Or.inl hh
    right
    exact show 3/4 < t from lt_of_not_ge (fun hl => ht ⟨by linarith,by linarith⟩)
  filter_upwards [hm] with z hz
  change mvfderiv (𝓡 2) (fun x => base f g (smoothStep z.1,x)) z.2 = A (smoothStep z.1) z.2
  rcases hz.1 with ht|ht
  · rw [smoothStep.of_lt ht,h0]
    simp only [base,sub_zero,one_smul,zero_smul,add_zero];rfl
  rw [smoothStep.of_gt ht,h1]
  simp only [base,sub_self,zero_smul,one_smul,zero_add];rfl

def Frozen (F : Movie) (f g : Map) : Prop :=
  (∀ t ≤ 0, F t = f) ∧ ∀ t ≥ 1, F t = g

def actualMap (J : JetSquare) (t : ℝ) : Map := coordinates ∘ (J (1,t)).bs

theorem realize (hf : Imm f) (hg : Imm g) (h : Field A)
    (h0 : A 0 = derivative f) (h1 : A 1 = derivative g) :
    ∃ F : Movie, Regular F ∧ Frozen F f g ∧ Rel A (slopes F) := by
  have hdim : Module.finrank ℝ P < Module.finrank ℝ V := by simp [P,V]
  have ha := immersionRel_satisfiesHPrincipleWith (𝓡 2) S 𝓘(ℝ,V) V 𝓘(ℝ,ℝ) ℝ
    (ε:=fun _ => 1) hdim ends_closed (fun _ => zero_lt_one) continuous_const
  obtain ⟨J,hJ,he,hfix,_⟩ := ha (clocked (formal hf hg h)) (fixed_formal hf hg h h0 h1)
  have hs : ContMDiff Scene 𝓘(ℝ,V) ∞ (fun z : ℝ × S => (J (1,z.1)).bs z.2) := by
    let i : C^∞⟮𝓘(ℝ,ℝ),ℝ;Square,Params⟯ :=
      ⟨fun t => (1,t),contMDiff_const.prodMk contMDiff_id⟩
    exact (J.reindex i).toFamilyOneJetSec.contMDiff_bs
  have hi (t : ℝ) : Immersion (𝓡 2) 𝓘(ℝ,V) (J (1,t)).bs ∞ :=
    ⟨hs.comp (f:=fun x => (t,x)) (contMDiff_const.prodMk contMDiff_id),fun x => by
      have he' := J.is_sol' (1,t) x
      change (J (1,t)).toOneJetSec x ∈ ImmRel at he'
      rw [← OneJetSec.isHolonomicAt_iff.mp (he t x)] at he'
      exact he'⟩
  have eq (s t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) (x : S) :
      J (s,t) x = clocked (formal hf hg h) t x :=
    hfix.forall_mem principal_le_nhdsSet (t,x) ⟨ht,mem_univ _⟩ s
  have bound (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) (x : S) :
      (J (1,t)).bs x = base f g (smoothStep t,x) :=
    congrArg (fun r : JetSpace => r.1.2) (eq 1 t ht x)
  refine ⟨actualMap J,⟨coordinates.contMDiff.comp hs,fun t => immersion_to_coords _ (hi t)⟩,
    ⟨?_,?_⟩,(h.retime smoothStep.smooth smoothStep.zero smoothStep.one).trans ?_⟩
  · intro t ht
    funext x
    rw [actualMap,comp_apply,bound t (by simp [ht]) x,smoothStep.of_lt (by linarith : t < 1/4)]
    simp [base]
  · intro t ht
    funext x
    rw [actualMap,comp_apply,bound t (by simp [ht]) x,smoothStep.of_gt (by linarith : 3/4 < t)]
    simp [base]
  refine ⟨record J,record_reg J,record_mono J,?_,?_,?_,?_⟩
  · intro t
    funext x
    exact congrArg jetLinear (hJ t x)
  · intro t
    funext x
    have hh : ⇑vector ∘ actualMap J t = (J (1,t)).bs :=
      funext fun p => vec_coord _
    change _ = mvfderiv (𝓡 2) (⇑vector ∘ actualMap J t) x
    rw [hh]
    exact congrArg jetLinear
      (OneJetSec.isHolonomicAt_iff.mp (he t x)).symm
  · intro s
    funext x
    exact congrArg jetLinear (eq s 0 (by simp) x)
  · intro s
    funext x
    exact congrArg jetLinear (eq s 1 (by simp) x)

end SphereQ.Loops
end
#print axioms SphereQ.Loops.realize
