import LobesHalves

/-!
# Rotations of the mixed and reflected spheres

A simultaneous half turn of source and target exchanges the two mixed
models. A target half turn carries the reflected round map to inward.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Function Topology
open scoped ContDiff Manifold

def turnX (a : ℝ) (Z : Y) : Y :=
  (Z.1,Real.cos a * Z.2.1 - Real.sin a * Z.2.2,Real.sin a * Z.2.1 + Real.cos a * Z.2.2)

def turnZ (a : ℝ) (Z : Y) : Y :=
  (Real.cos a * Z.1 - Real.sin a * Z.2.1,Real.sin a * Z.1 + Real.cos a * Z.2.1,Z.2.2)

theorem turnX_smooth : ContDiff ℝ ∞ (uncurry turnX) := by
  unfold uncurry turnX; fun_prop
theorem turnZ_smooth : ContDiff ℝ ∞ (uncurry turnZ) := by
  unfold uncurry turnZ; fun_prop

theorem turnX_inv (a : ℝ) (Z : Y) : turnX (-a) (turnX a Z) = Z := by
  simp only [turnX,Real.cos_neg,Real.sin_neg]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · dsimp; linear_combination Z.2.1 * Real.sin_sq_add_cos_sq a
  · dsimp; linear_combination Z.2.2 * Real.sin_sq_add_cos_sq a

theorem turnZ_inv (a : ℝ) (Z : Y) : turnZ (-a) (turnZ a Z) = Z := Mount.rotate_inv a Z

theorem turnZ_sq (a : ℝ) (Z : Y) : TestSpheres.sq (turnZ a Z) = TestSpheres.sq Z := by
  change WallSwitch.radialSq (Mount.rotate a Z) + Z.2.2^2 =
    WallSwitch.radialSq Z + Z.2.2^2
  rw [Mount.rotate_sq]

theorem turnX_chart (a : ℝ) : WallSwitch.Chart (turnX a) :=
  WallSwitch.Chart.of_inverse (r := turnX (-a))
    (turnX_smooth.comp (f := Prod.mk a) (contDiff_const.prodMk contDiff_id))
    (turnX_smooth.comp (f := Prod.mk (-a)) (contDiff_const.prodMk contDiff_id)) (turnX_inv a)

theorem turnZ_chart (a : ℝ) : WallSwitch.Chart (turnZ a) :=
  WallSwitch.Chart.of_inverse (r := turnZ (-a))
    (turnZ_smooth.comp (f := Prod.mk a) (contDiff_const.prodMk contDiff_id))
    (turnZ_smooth.comp (f := Prod.mk (-a)) (contDiff_const.prodMk contDiff_id)) (turnZ_inv a)

theorem post_join {F : Map} (hf : Good univ F) (T : ℝ → Y → Y)
    (hs : ContDiff ℝ ∞ (uncurry T)) (hi : ∀ s, WallSwitch.Chart (T s))
    (h0 : ∀ Z, T 0 Z = Z) : Joined univ F (T Real.pi ∘ F) := by
  have hr : Regular (fun _ => F) :=
    ⟨hf.imm.1.comp contMDiff_snd,fun _ => hf.imm⟩
  have h := hr.post (v := fun t => T (Real.pi*t))
    (hs.comp (f := fun z : ℝ × Y => (Real.pi*z.1,z.2))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)) (fun _ => (hi _).rank)
  refine ⟨_,⟨h.1,fun t => ⟨h.2 t,?_,fun _ => mem_univ _⟩⟩,?_,?_⟩
  · rintro Z p ⟨hp,he⟩
    apply hf.free (F (p 0)) p
    exact ⟨hp,fun i => (hi (Real.pi*t)).inj ((he i).trans (he 0).symm)⟩
  · funext x; simp [h0]
  · funext x; simp

theorem reflected_inward : Joined univ reflected inward := by
  have h := post_join (F := reflected) (round_end ▸ round_good 1) turnX
    turnX_smooth turnX_chart (by intro Z; simp [turnX])
  have he : turnX Real.pi ∘ reflected = inward := by
    funext x
    change turnX Real.pi (reflected x) = -(outward x)
    simp [turnX,reflected,revolve,profile]
    rfl
  rwa [he] at h

def sourceTurn (a : ℝ) (x : S) : S :=
  ⟨vector (turnZ a (outward x)),by
    rw [mem_sphere_zero_iff_norm]
    have h := TestSpheres.coordinates_sq (vector (turnZ a (outward x)))
    rw [coord_vec,turnZ_sq,unit_sq] at h
    nlinarith [norm_nonneg (vector (turnZ a (outward x)))]⟩

theorem source_val (a : ℝ) (x : S) : outward (sourceTurn a x) = turnZ a (outward x) := coord_vec _

theorem source_inv (a : ℝ) : LeftInverse (sourceTurn (-a)) (sourceTurn a) := by
  intro x
  apply outward_inj
  rw [source_val,source_val,turnZ_inv]

theorem source_val_smooth : ContMDiff Scene 𝓘(ℝ,V) ∞
    (fun z : ℝ × S => (sourceTurn z.1 z.2).val) := by
  have ht : ContMDiff Scene 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × S → ℝ) := contMDiff_fst
  have hf : ContMDiff Scene 𝓘(ℝ,Y) ∞ (fun z : ℝ × S => turnZ z.1 (outward z.2)) :=
    turnZ_smooth.contMDiff.comp (f := fun z : ℝ × S => (z.1,outward z.2))
      (ht.prodMk_space (outward_regular.1.comp (f := (Prod.snd : ℝ × S → S)) contMDiff_snd))
  change ContMDiff Scene 𝓘(ℝ,V) ∞ (fun z : ℝ × S => vector (turnZ z.1 (outward z.2)))
  exact vector.contMDiff.comp (f := fun z : ℝ × S => turnZ z.1 (outward z.2)) hf

theorem source_smooth : ContMDiff Scene (𝓡 2) ∞ (uncurry sourceTurn) := by
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact source_val_smooth.codRestrict_sphere (n := 2) (fun z => (sourceTurn z.1 z.2).property)

theorem source_slice (a : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (sourceTurn a) :=
  source_smooth.comp (f := Prod.mk a) (contMDiff_const.prodMk contMDiff_id)

theorem pre_imm {F : Map} (hf : Imm F) (a : ℝ) : Imm (F ∘ sourceTurn a) := by
  have hs := source_slice a
  refine ⟨hf.1.comp hs,fun x => ?_⟩
  have hd := (hs x).mdifferentiableAt (by simp)
  have hi := ((source_slice (-a)) (sourceTurn a x)).mdifferentiableAt (by simp)
  have hin : Injective (mfderiv (𝓡 2) (𝓡 2) (sourceTurn a) x) := by
    intro v w he
    have h := congrArg (mfderiv (𝓡 2) (𝓡 2) (sourceTurn (-a)) (sourceTurn a x)) he
    have h' : mfderiv (𝓡 2) (𝓡 2) (sourceTurn (-a) ∘ sourceTurn a) x v =
        mfderiv (𝓡 2) (𝓡 2) (sourceTurn (-a) ∘ sourceTurn a) x w := by
      rw [mfderiv_comp x hi hd]
      exact h
    rw [(source_inv a).id,mfderiv_id] at h'
    exact h'
  change Injective (mfderiv (𝓡 2) 𝓘(ℝ,Y) (F ∘ sourceTurn a) x)
  rw [mfderiv_comp x ((hf.1 _).mdifferentiableAt (by simp)) hd]
  exact (hf.2 _).comp hin

theorem pre_join {F : Map} (hf : Good univ F) : Joined univ F (F ∘ sourceTurn Real.pi) := by
  have h : Smooth (fun s => F ∘ sourceTurn s) := hf.imm.1.comp source_smooth
  have h' := h.retime (φ := fun t => Real.pi*t) (contDiff_const.mul contDiff_id)
  refine ⟨_,⟨h',fun t => ⟨pre_imm hf.imm _,?_,fun _ => mem_univ _⟩⟩,?_,?_⟩
  · rintro Z p ⟨hp,he⟩
    exact hf.free Z (sourceTurn (Real.pi*t) ∘ p) ⟨(source_inv _).injective.comp hp,he⟩
  · funext x
    have hx : sourceTurn 0 x = x := outward_inj (by rw [source_val]; simp [turnZ])
    simp [hx]
  · simp

theorem source_pi (x : S) : lat (sourceTurn Real.pi x) = -lat x := by
  simp [lat,source_val,turnZ]

theorem conjugate_split (x : S) :
    turnZ Real.pi (splitMap (sourceTurn Real.pi x)) = splitMap x := by
  simp [splitMap,lobe,revolve,profile,source_val,turnZ,axial,gain]

theorem conjugate_smooth (x : S) :
    turnZ Real.pi (smoothMap (sourceTurn Real.pi x)) = smoothMap x := by
  simp [smoothMap,revolve,profile,source_val,turnZ,outerAxis,outerGain,term]

theorem mixed_join : Joined univ firstMixed secondMixed := by
  have h₁ := pre_join first_good
  obtain ⟨Q,hQ,_,he⟩ := h₁
  have hg : Good univ (firstMixed ∘ sourceTurn Real.pi) := he ▸ hQ.good 1
  have h₂ := post_join hg turnZ turnZ_smooth turnZ_chart (by intro Z; simp [turnZ])
  have h : turnZ Real.pi ∘ firstMixed ∘ sourceTurn Real.pi = secondMixed := by
    funext x
    simp only [Function.comp_apply]
    rcases le_total (lat x) 0 with hx|hx
    · rw [first_high (by rw [source_pi]; linarith : -1/4 ≤ lat (sourceTurn Real.pi x)),
        second_low (by linarith : lat x ≤ 1/4),conjugate_smooth]
    · rw [first_low (by rw [source_pi]; linarith : lat (sourceTurn Real.pi x) ≤ 1/4),
        second_high (by linarith : -1/4 ≤ lat x),conjugate_split]
  rw [h] at h₂
  exact (pre_join first_good).trans h₂

end SphereQ.Lobes
