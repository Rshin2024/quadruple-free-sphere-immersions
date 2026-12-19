import MountTests

/-!
# Recovering the same ordered sheets on the connected sphere
-/

noncomputable section
namespace Mount
open Set Filter Topology
open TestSpheres (Pt Param z residual quadruple fourDistinct labels Ready Scale
  crossing crossingPt priorFive priorFour)
open SphereQ (S Map U)
open ChartMovie.Crossing (World Fibres Patches UniqueEvent)
open scoped ContDiff

structure Index (n : ℕ) (g : Fin n → Fin 5) : Prop where
  inj : Function.Injective g
  all : ∀ i, Active 0 n i ↔ ∃ j, g j = i

theorem index_four : Index 4 TestSpheres.firstFour := by
  refine ⟨Fin.succAbove_right_injective,fun i => ?_⟩
  constructor
  · intro hi
    exact Fin.exists_succAbove_eq (show i ≠ 4 by omega)
  · rintro ⟨j,rfl⟩
    fin_cases j <;> decide

theorem index_five : Index 5 id :=
  ⟨Function.injective_id,fun i => iff_of_true ⟨Nat.zero_le _,i.isLt⟩ ⟨i,rfl⟩⟩

theorem study_open : IsOpen {X | study X} := by
  have hl : IsClosed {X | TestSpheres.lowerRegion X} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd.fst).inter
        (isClosed_le continuous_snd.snd continuous_const))
  have hd : Continuous (fun X => WallSwitch.distSq 0 (box X)) :=
    (WallSwitch.dist_cont _).comp box_chart.smooth.continuous
  exact (hl.isOpen_compl.inter (isOpen_lt continuous_const continuous_snd.snd)).inter
    (isOpen_lt hd continuous_const)

theorem origin_study : study 0 := by
  norm_num [study,Main,TestSpheres.lowerRegion,WallSwitch.distSq,box]

theorem crossing_study {r : ℝ} (h : Scale r) (s : Bool) (i : Fin 5) :
    study (crossingPt r s i) := by
  have hp := h.crossing_ready s i
  apply (ready_stage hp 0 5).config.study_of_event
  exact (all_five hp _).mpr ⟨i,(TestSpheres.crossing_quadruple r s i _).mpr rfl⟩

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)
  {n : ℕ} {γ : ℝ → Param} {X : Pt} {g : Fin n → Fin 5} {l : Fin 4 → Fin n}
  {r : ℝ}

def localMovie (n : ℕ) (γ : ℝ → Param) (b : Signs) (X : Pt) : SphereQ.Movie :=
  fun t y => W.localPoint (W.run 0 n γ b t y) - X

def patchSet (a : Fin 4 → Fin 5) (j : Fin 4) : Set S := {y | W.label y = some (a j)}

theorem local_regular (hf : SphereQ.Imm f) (hc : ContDiff ℝ ∞ γ)
    (hp : ∀ t, Ready (γ t)) (n : ℕ) (b : Signs) (X : Pt) :
    SphereQ.Regular (W.localMovie n γ b X) := by
  have h := W.regular_run hf hc (fun t => ready_stage (hp t) 0 n) b
  apply h.post (v := fun _ Y => W.localPoint Y - X)
    ((W.local_chart.smooth.comp contDiff_snd).sub contDiff_const)
  intro t Y
  rw [(((W.local_chart.smooth.differentiable (by simp) Y).hasFDerivAt).sub_const X).fderiv]
  exact W.local_chart.rank _

theorem label_open (hf : SphereQ.Imm f) (i : Fin 5) : IsOpen {y | W.label y = some i} := by
  have hc : Continuous W.oldCode :=
    (continuous_const (y := W.scale⁻¹)).smul (WallSwitch.transverse.continuous.comp
      (W.C.inverse_smooth.continuous.comp hf.1.continuous))
  have he : {y | W.label y = some i} = {y | ‖read i (W.oldCode y)‖ < 4} :=
    Set.ext fun _ => tag_some
  rw [he]
  exact isOpen_lt ((read_chart i).smooth.continuous.comp hc).norm continuous_const

theorem patches (hf : SphereQ.Imm f) {a : Fin 4 → Fin 5} (ha : Function.Injective a) :
    Patches (W.patchSet a) := by
  refine ⟨fun _ => W.label_open hf _,fun i j h => Set.disjoint_left.mpr ?_⟩
  intro y hi hj
  exact h (ha (Option.some.inj (hi.symm.trans hj)))

theorem local_hit (n : ℕ) (γ : ℝ → Param) (b : Signs) (X : Pt) (w : World) (y : S) :
    W.localMovie n γ b X w.1 y = w.2 ↔ W.run 0 n γ b w.1 y = W.world (X + w.2) := by
  rw [localMovie,sub_eq_iff_eq_add,add_comm]
  exact ⟨fun he => by rw [← he,W.world_local],fun he => by rw [he,W.local_world]⟩

theorem local_fibres (hg : Index n g) (hp : ∀ t, Ready (γ t)) (hx : study X)
    (ho : TestSpheres.onlyLabels g l γ X) (b : Signs) :
    ∀ᶠ w in 𝓝 0, Fibres (W.localMovie n γ b X) (W.patchSet (g ∘ l)) w
      (fun k => TestSpheres.levels γ 0 X (z ∘ g ∘ l) (TestSpheres.orientation ∘ b ∘ g ∘ l) w k = 0) := by
  have ht : Tendsto (fun w : World => X + w.2) (𝓝 0) (𝓝 X) := by
    have hc : Continuous (fun w : World => X + w.2) := continuous_const.add continuous_snd
    simpa using hc.tendsto 0
  filter_upwards [ho,ht.eventually (study_open.eventually_mem hx)] with w hw hs
  have hq := ready_stage (hp w.1) 0 n
  have hx' : study (X+w.2) := hs
  constructor
  · intro y hy
    obtain ⟨i,hi,hl,hr⟩ := (W.world_fibre hq.config b hx'
      ((W.local_hit n γ b X w y).mp hy)).2
    obtain ⟨j,rfl⟩ := (hg.all i).mp ((hq.live_iff i).mp hl)
    obtain ⟨k,hk⟩ := hw j hr
    exact ⟨k,by change W.label y = some (g (l k)); rw [hk,hi]⟩
  intro k
  have hk := (hg.all (g (l k))).mpr ⟨l k,rfl⟩
  have hbranch := W.slice_fibre hq b hx' (g (l k))
  constructor
  · simp only [TestSpheres.levels,zero_add,Function.comp_apply,mul_eq_zero,
      or_iff_right (TestSpheres.orientation_sign _).ne]
    constructor
    · intro he
      obtain ⟨y,⟨hy,hv⟩,_⟩ := hbranch.mp ⟨hk,he⟩
      exact ⟨y,hy,(W.local_hit n γ b X w y).mpr hv⟩
    · rintro ⟨y,hy,hv⟩
      obtain ⟨i,hi,_,hr⟩ := (W.world_fibre hq.config b hx'
        ((W.local_hit n γ b X w y).mp hv)).2
      have hki : i = g (l k) := Option.some.inj (hi.symm.trans hy)
      rw [← hki]
      exact hr
  · intro y hy y' hy' hv hv'
    exact W.world_unique hq.config hx' ((W.local_hit n γ b X w y).mp hv)
      ((W.local_hit n γ b X w y').mp hv') (hy.trans hy'.symm)

theorem local_multiple (n : ℕ) (γ : ℝ → Param) (b : Signs) (X : Pt) (t : ℝ) (Y : Pt) :
    fourDistinct (W.localMovie n γ b X t) Y ↔
      fourDistinct (W.run 0 n γ b t) (W.world (X+Y)) := by
  exact exists_congr fun a => and_congr_right fun _ => forall_congr' fun j =>
    W.local_hit n γ b X (t,Y) (a j)

theorem unique_four (hf : SphereQ.Free f) (h : Scale r) (s : Bool) (b : Signs) :
    UniqueEvent (W.localMovie 4 (priorFour r s) b 0) := by
  refine Eventually.of_forall fun t Y he => ?_
  unfold ChartMovie.Pasting.NoFourAt at he
  push Not at he
  have hh := (W.local_multiple 4 (priorFour r s) b 0 t Y).mp he
  obtain ⟨ht,hY⟩ := (W.four_singular hf h b (-TestSpheres.velocity s * t) _).mp hh
  exact ⟨(mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (TestSpheres.velocity_ne s)),
    by simpa using W.world_chart.inj hY⟩

theorem unique_five (hf : SphereQ.Free f) (h : Scale r) (s : Bool) (i : Fin 5) (b : Signs) :
    UniqueEvent (W.localMovie 5 (priorFive r s i) b (crossingPt r s i)) := by
  have ht : Tendsto (fun t => TestSpheres.eventTime r s i - t)
      (𝓝 (0:ℝ)) (𝓝 (TestSpheres.eventTime r s i)) := by
    have hc : Continuous (fun t => TestSpheres.eventTime r s i - t) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (TestSpheres.loop_isolated h.pos h.small s i)] with t hh Y he
  unfold ChartMovie.Pasting.NoFourAt at he
  push Not at he
  have hm := (W.local_multiple 5 (priorFive r s i) b (crossingPt r s i) t Y).mp he
  have hc := (ready_stage (h.loop_ready (TestSpheres.eventTime r s i-t)) 0 5).config
  obtain ⟨j,hj⟩ := (all_five (h.loop_ready _) _).mp ((W.four_iff hf hc b _).mp hm)
  rw [W.local_world] at hj
  obtain ⟨hu,_,hy⟩ := hh j _ hj
  exact ⟨by linarith,add_left_cancel (hy.trans (add_zero _).symm)⟩

end Window
end Mount
