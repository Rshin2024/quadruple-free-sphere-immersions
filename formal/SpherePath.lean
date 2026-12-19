import SphereOpen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Smooth quadruple-free deformation versus path components

We use local interpolation and compactness of the sphere. No smoothing
or genericity results about the immersion space are assumed.
-/

noncomputable section
open Set Filter Function Metric
open scoped Manifold ContDiff Topology
namespace SphereQ

def line (f g : Surface) (s : ℝ) : Surface :=
  ⟨fun x => (1-s) • f.map x + s • g.map x,
    ((contMDiff_const (c:=1-s) (I':=𝓘(ℝ,ℝ))).smul f.smooth).add ((contMDiff_const (c:=s) (I':=𝓘(ℝ,ℝ))).smul g.smooth)⟩

@[simp] theorem line_zero (f g : Surface) : line f g 0 = f := by
  simp [line]

@[simp] theorem line_one (f g : Surface) : line f g 1 = g := by
  simp [line]

@[simp] theorem line_same (f : Surface) (s : ℝ) : line f f s = f := by
  have h : (fun x => (1-s) • f.map x + s • f.map x) = f.map := by
    funext x
    rw [←add_smul,sub_add_cancel,one_smul]
  exact (show Function.Injective Surface.map from by rintro ⟨_,_⟩ ⟨_,_⟩ rfl;rfl) h

theorem line_smooth (f g : Surface) : Smooth (fun t => (line f g t).map) :=
  by
    have hf : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (@Prod.fst ℝ S) := contMDiff_fst
    exact (((contMDiff_const (c:=(1:ℝ))).sub hf).smul (f.smooth.comp contMDiff_snd)).add
      (hf.smul (g.smooth.comp contMDiff_snd))

theorem FirstOrder.line_family (f : Surface) :
    FirstOrder (fun z : Surface × ℝ => line f z.1 z.2) := by
  constructor
  · have ht : Continuous (fun z : (Surface × ℝ) × S => z.1.2) := continuous_fst.snd
    have hb : Continuous (fun z : (Surface × ℝ) × S => z.1.1.map z.2) :=
      Surface.eval.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (((continuous_const (y:=(1:ℝ))).sub ht).smul
      (f.smooth.continuous.comp continuous_snd)).add (ht.smul hb)
  intro x
  have formula (g : Surface) (s : ℝ) (p : P) :
      fderiv ℝ ((line f g s).rep x) p =
        (1-s) • fderiv ℝ (f.rep x) p + s • fderiv ℝ (g.rep x) p := by
    have d (u : Surface) := ((u.rep_smooth x).differentiable (by simp) p).hasFDerivAt
    exact (((d f).const_smul (1-s)).add ((d g).const_smul s)).fderiv
  simp_rw [formula]
  have ht : Continuous (fun z : (Surface × ℝ) × P => z.1.2) := continuous_fst.snd
  have hb : Continuous (fun z : (Surface × ℝ) × P => fderiv ℝ (z.1.1.rep x) z.2) :=
    (Surface.deriv_eval x).comp (continuous_fst.fst.prodMk continuous_snd)
  exact (((continuous_const (y:=(1:ℝ))).sub ht).smul
    (((f.rep_smooth x).continuous_fderiv (by simp)).comp continuous_snd)).add (ht.smul hb)

theorem near_line {u : U} (hu : IsOpen u) (f : Surface) (hf : Good u f.map) :
    ∀ᶠ g in 𝓝 f, ∀ s ∈ Icc (0:ℝ) 1, Good u (line f g s).map := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  exact (FirstOrder.line_family f).good (t:=(f,s)) hu (by simp [hf])

theorem near_join {u : U} (hu : IsOpen u) (f : Surface) (hf : Good u f.map) :
    ∀ᶠ g in 𝓝 f, Joined u f.map g.map := by
  filter_upwards [near_line hu f hf] with g hg
  let H : Movie := fun t => (line f g (Real.smoothTransition t)).map
  have h : Allowed u H := ⟨(line_smooth f g).retime Real.smoothTransition.contDiff,
    fun _ => hg _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩
  exact ⟨H,h,by simp [H],by simp [H]⟩

theorem path_to_join {u : U} (hu : IsOpen u) (f g : Surface)
    (h : JoinedIn (admissible u) f g) : Joined u f.map g.map := by
  obtain ⟨p,hp⟩ := h
  let B := {t | Joined u f.map (p t).map}
  have hn (t) : ∀ᶠ s in 𝓝 t, Joined u (p t).map (p s).map :=
    (p.continuous.continuousAt (x:=t)).eventually (near_join hu _ (hp t))
  have hcl : IsClopen B := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hn t] with s hs
      exact fun h => ht (Joined.trans h hs.symm)
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hn t] with s hs
      exact Joined.trans ht hs
  have init : 0 ∈ B := by
    change Joined u f.map (p 0).map
    have hf : f ∈ admissible u := by simpa using hp 0
    rw [p.source]
    exact Joined.refl hf
  have h1 : Joined u f.map (p 1).map :=
    (show 1 ∈ B by rw [hcl.eq_univ ⟨0,init⟩];exact mem_univ _)
  rwa [p.target] at h1

theorem surface_ext {f g : Surface} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem join_to_path {u : U} {f g : Surface} (h : Joined u f.map g.map) :
    JoinedIn (admissible u) f g := by
  obtain ⟨F,hF,h0,h1⟩ := h
  refine JoinedIn.ofLine (slices_continuous hF.smooth).continuousOn
    (surface_ext h0) (surface_ext h1) ?_
  rintro y ⟨t,_,rfl⟩
  exact hF.good t

theorem path_iff_regular {u : U} (hu : IsOpen u) (f g : Surface) :
    JoinedIn (admissible u) f g ↔ Joined u f.map g.map :=
  ⟨path_to_join hu f g,join_to_path⟩

abbrev Space (u : U) := ↥(admissible u)

def realized {u : U} (f : Objects u) : Space u :=
  ⟨⟨f.val,f.property.imm.1⟩,f.property⟩

def forgetSurface {u : U} (f : Space u) : Objects u :=
  ⟨f.val.map,f.property⟩

theorem actual_iff {u : U} (hu : IsOpen u) (f g : Space u) :
    _root_.Joined f g ↔ Joined u f.val.map g.val.map :=
  (joinedIn_iff_joined f.property g.property).symm.trans (path_iff_regular hu _ _)

theorem same_iff {u : U} (hu : IsOpen u) (f g : Objects u) :
    _root_.Joined (realized f) (realized g) ↔ cls f = cls g :=
  (actual_iff hu _ _).trans classes_eq.symm

abbrev Components := ZerothHomotopy (Space univ)

def componentEquiv (u : U) (hu : IsOpen u) : ZerothHomotopy (Space u) ≃ Classes u where
  toFun := Quotient.lift (fun x => cls (forgetSurface x))
    (fun x y h => classes_eq.mpr ((actual_iff hu x y).mp h))
  invFun := Quotient.lift (fun x => ZerothHomotopy.mk (realized x))
    (fun x y h => Quotient.sound ((actual_iff hu (realized x) (realized y)).mpr h))
  left_inv := by intro x;induction x using Quotient.inductionOn with | _ => rfl
  right_inv := by intro x;induction x using Quotient.inductionOn with | _ => rfl

end SphereQ
end
#print axioms SphereQ.near_join
#print axioms SphereQ.path_iff_regular
#print axioms SphereQ.componentEquiv
