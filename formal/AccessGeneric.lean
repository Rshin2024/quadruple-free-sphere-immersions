import AccessTriples

/-!
# Generic representatives in arbitrary open targets

The polynomial maps converge to the original immersion in the compact-open
smooth topology. The open condition of avoiding quadruples and the local
line homotopy therefore apply in any open target, including a puncture.
-/

noncomputable section
open Set Filter Function MeasureTheory SphereQ.GP
open scoped ContDiff Topology Manifold
namespace SphereQ.Access

structure Generic (f : Map) : Prop where
  pairs : Pairs f
  triples : Triples f
  finite : (tripleValues f).Finite

variable {f : Map} {u : U}

def changedSurface (h : Imm f) (B : Coeff) : Surface :=
  ⟨adjust f B,adjust_smooth h B⟩

theorem higher_joint {G : Coeff × P → Y} (hg : ContDiff ℝ ∞ G) (n : ℕ) :
    Continuous (fun z : Coeff × P => iteratedFDeriv ℝ n (fun p => G (z.1,p)) z.2) := by
  let i := ContinuousLinearMap.inr ℝ Coeff P
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin n => i)
  have heq (z : Coeff × P) :
      iteratedFDeriv ℝ n (fun p => G (z.1,p)) z.2 = A (iteratedFDeriv ℝ n G z) := by
    let a := (z.1,(0 : P))
    let g := fun w => G (a+w)
    have hs : ContDiff ℝ ∞ g := hg.comp (contDiff_const.add contDiff_id)
    rw [show (fun p => G (z.1,p)) = g ∘ i by funext p; simp [g,a,i]]
    rw [i.iteratedFDeriv_comp_right hs z.2 (mod_cast le_top)]
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left]
    have hh : a+i z.2 = z := by simp [a,i]
    rw [hh]
    rfl
  simp_rw [heq]
  exact A.continuous.comp (hg.continuous_iteratedFDeriv (mod_cast le_top))

theorem changed_continuous (h : Imm f) : Continuous (changedSurface h) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · have hc : Continuous (fun z : Coeff × S => adjust f z.1 z.2) :=
      (h.1.continuous.comp continuous_snd).add
        (continuous_fst.clm_apply (feature_sphere.continuous.comp continuous_snd))
    exact ContinuousMap.continuous_of_continuous_uncurry _ hc
  · exact continuous_pi fun c =>
      ContinuousMap.continuous_of_continuous_uncurry _ (adjust_jet_joint h c).continuous
  · exact continuous_pi fun n => continuous_pi fun c =>
      ContinuousMap.continuous_of_continuous_uncurry _ (higher_joint (adjust_joint h c) n)

theorem changed_tends (h : Imm f) : Tendsto (changedSurface h) (𝓝 0) (𝓝 ⟨f,h.1⟩) := by
  have he : changedSurface h 0 = ⟨f,h.1⟩ :=
    surface_ext (by funext x; change adjust f 0 x = _; simp [adjust])
  rw [← he]
  exact (changed_continuous h).tendsto _

/-- An arbitrary neighbourhood of the original point of the smooth
mapping space contains a self-transverse representative of the same
quadruple-free class, with only finitely many transverse triple values. -/
theorem generic_near (hu : IsOpen u) (h : Good u f)
    {V : Set Surface} (hV : V ∈ 𝓝 (⟨f,h.imm.1⟩ : Surface)) :
    ∃ g ∈ V, Good u g.map ∧ Generic g.map ∧ Joined u f g.map := by
  let F : Surface := ⟨f,h.imm.1⟩
  have hnear : ∀ᶠ g in 𝓝 F, g ∈ V ∧ Good u g.map ∧ Joined u f g.map :=
    (eventually_mem_set.mpr hV).and
      (((open_admissible hu).eventually_mem (show F ∈ admissible u from h)).and
        (near_join hu F h))
  obtain ⟨B,⟨hp,ht⟩,hv,hg,hj⟩ := small_choice ((pairs_ae h.imm).and (triples_ae h.imm))
    ((changed_tends h.imm).eventually hnear)
  exact ⟨changedSurface h.imm B,hv,hg,⟨hp,ht,ht.finite hg.imm⟩,hj⟩

theorem generic_joined (hu : IsOpen u) (h : Good u f) :
    ∃ g : Map, Good u g ∧ Generic g ∧ Joined u f g := by
  obtain ⟨g,_,hg,hg',hj⟩ := generic_near hu h univ_mem
  exact ⟨g.map,hg,hg',hj⟩

theorem generic_in_class (hu : IsOpen u) (x : Classes u) :
    ∃ g : Map, At u g x ∧ Generic g := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,_,hg,hj⟩ := generic_joined hu f.property
  exact ⟨g,At.transport ⟨f.property,rfl⟩ hj,hg⟩

theorem avoid_point_near {a : Y} (h : Imm f) (ha : a ∉ range f) :
    ∀ᶠ g in 𝓝 (⟨f,h.1⟩ : Surface), a ∉ range g.map := by
  suffices ∀ᶠ g in 𝓝 (⟨f,h.1⟩ : Surface), ∀ x, g.map x ≠ a from
    this.mono fun _ h' ⟨x,hx⟩ => h' x hx
  apply uniform_eventual
  intro x
  exact Surface.eval.continuousAt.eventually_ne fun he => ha ⟨x,he⟩

theorem generic_avoiding (hu : IsOpen u) (h : Good u f)
    {a b : Y} (ha : a ∉ range f) (hb : b ∉ range f) :
    ∃ g : Map, Good u g ∧ Generic g ∧ Joined u f g ∧ a ∉ range g ∧ b ∉ range g := by
  obtain ⟨g,⟨ha',hb'⟩,hg,hr,hj⟩ := generic_near hu h
    ((avoid_point_near h.imm ha).and (avoid_point_near h.imm hb))
  exact ⟨g.map,hg,hr,hj,ha',hb'⟩

end SphereQ.Access
end
#print axioms SphereQ.Access.generic_near
#print axioms SphereQ.Access.generic_in_class
