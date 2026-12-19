import FootPathFrame

/-!
# A common stereographic chart for both sets of feet

A chart missing none of the eight centres suffices. A smooth cutoff of
the source parameter is used only to extend each chart germ to a map of
the whole plane. The orientation test is transported by the actual
coordinate-change determinants.
-/

noncomputable section
namespace SphereQ.Attachments.FeetPath
open Set Filter Function Topology
open Tubes (J Placement)
open TestSpheres (orientation)
open scoped ContDiff Manifold

theorem param_injective (x : S) : Injective (param x) :=
  LeftInverse.injective (g := (chartAt P x : S → P)) (f := param x) (coord_param x)

theorem common_chart (a b : Placement) :
    ∃ c : S, (∀ i, a i 0 ∈ (chartAt P c).source) ∧ ∀ i, b i 0 ∈ (chartAt P c).source := by
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (E := V) |>.mpr zero_le_one).to_subtype
  let : Infinite S := Infinite.of_injective (param x) (param_injective x)
  obtain ⟨y,hy⟩ := ((finite_range fun i => a i 0).union (finite_range fun i => b i 0)).exists_notMem
  have : Fact (Module.finrank ℝ V = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : (chartAt P (-y)).source = ({y}ᶜ : Set S) := by
    change (stereographic' 2 (- -y)).source = _
    rw [neg_neg,stereographic'_source]
  refine ⟨-y,fun i => ?_,fun i => ?_⟩
  · rw [hc]
    exact fun he => hy (.inl ⟨i,he⟩)
  · rw [hc]
    exact fun he => hy (.inr ⟨i,he⟩)

structure Germ (c : S) (a : P → S) (F : P → P) : Prop where
  smooth : ContDiff ℝ ∞ F
  agrees : a =ᶠ[𝓝 0] param c ∘ F

variable {c : S} {a b : P → S} {F G : P → P}

theorem prepare (ha : ContMDiff 𝓘(ℝ,P) (𝓡 2) ∞ a) (hc : a 0 ∈ (chartAt P c).source) :
    ∃ F, Germ c a F := by
  have hv : ∀ᶠ p in 𝓝 0, a p ∈ (chartAt P c).source :=
    (ha.continuous.tendsto 0).eventually ((chartAt P c).open_source.eventually_mem hc)
  obtain ⟨_,hh⟩ := ChartMovie.Crossing.saturation P
  obtain ⟨β,hβ,_,he,hm,_⟩ := hh _ hv
  refine ⟨(chartAt P c ∘ a) ∘ β,contDiff_iff_contDiffAt.mpr fun p =>
    (chart_comp ha (hm p)).1.comp _ hβ.contDiffAt,?_⟩
  have hg := (chart_comp ha hc).2
  filter_upwards [he,hg] with p hp hw
  simp only [comp_apply,hp,id_eq]
  exact hw

theorem Germ.center (h : Germ c a F) : a 0 = param c (F 0) := h.agrees.self_of_nhds

theorem Germ.polar (h : Germ c a F) :
    Attachments.polar a 0 = Attachments.polar (param c) (F 0) * jac (fderiv ℝ F 0) :=
  polar_change (param_smooth c) h.smooth.contDiffAt h.agrees

theorem param_sign (c : S) (p : P) : 0 < orientation (twist c) * polar (param c) p := by
  rw [← patch_eq_param]
  exact polar_patch c p

theorem param_same (c : S) (p q : P) :
    0 < polar (param c) p * polar (param c) q := by
  have h := mul_pos (param_sign c p) (param_sign c q)
  rw [mul_mul_mul_comm,← pow_two,(Mount.orient _).sq,one_mul] at h
  exact h

theorem same_jac (h : Germ c a F) (h' : Germ c b G) (hp : 0 < polar a 0 * polar b 0) :
    0 < jac (fderiv ℝ F 0) * jac (fderiv ℝ G 0) := by
  rw [h.polar,h'.polar,mul_mul_mul_comm] at hp
  exact (mul_pos_iff_of_pos_left (param_same c _ _)).mp hp

theorem distinct_centers {u : U} {f : Map} {K : Kit} (h : Valid u f K)
    {g : J → P → P} (hg : ∀ i, Germ c (K.foot i) (g i)) :
    Injective (fun i => g i 0) := by
  intro i j he
  have hi : ‖(0:P)‖ ≤ K.rim i := by rw [norm_zero]; exact (h.rim_pos i).le
  have hj : ‖(0:P)‖ ≤ K.rim j := by rw [norm_zero]; exact (h.rim_pos j).le
  exact (h.disjoint i 0 j 0 hi hj
    ((hg i).center.trans ((congrArg (param c) he).trans (hg j).center.symm))).1

end SphereQ.Attachments.FeetPath
