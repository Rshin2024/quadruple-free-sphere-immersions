import MountImage

/-!
# Assembling the five disjoint feet on one copy of the plane

The profiles are identical to the old wall throughout an open annulus.
This gives one smooth family and spatial rank across the boundary of
every replacement, including when some disks are completely retracted.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks
open WallSwitch (Chart vec wall distSq)
open TestSpheres (Pt Param z)
open scoped ContDiff

abbrev Values := Fin 5 → ℝ
abbrev Signs := Fin 5 → Bool

def foot (i : Fin 5) (p : Plane) := base i + (1/100:ℝ) • p
def read (i : Fin 5) (u : Plane) := (100:ℝ) • (u - base i)
def site (i : Fin 5) (u : Plane) := ‖read i u‖ < 4

open Classical in
def tag (u : Plane) : Option (Fin 5) :=
  if h : ∃ i, site i u then some h.choose else none

def dispatch (R s : Values) (b : Signs) : Option (Fin 5) → Plane → Pt
  | none => wall
  | some i => fun u => arm i (b i) (R i) (s i) (read i u)

def assembly (R s : Values) (b : Signs) (u : Plane) := dispatch R s b (tag u) u

structure Valid (R s : Values) : Prop where
  radius : ∀ i, rangeR (R i)
  weight : ∀ i, s i ∈ Icc (0:ℝ) 1

structure Config (q : Param) (R s : Values) : Prop where
  u : q.1 ≤ 1
  v : |q.2| ≤ 1/1000
  shapes : ∀ i, Shape q i (R i) (s i)

theorem Config.valid {q : Param} {R s : Values} (h : Config q R s) : Valid R s :=
  ⟨fun i => (h.shapes i).radius,fun i => (h.shapes i).weight⟩

variable {p u v : Plane} {i j : Fin 5} {R s : Values} {b : Signs}

@[simp] theorem foot_read (i : Fin 5) (u : Plane) : foot i (read i u) = u := by
  rw [foot,read,smul_smul,show (1/100:ℝ)*100 = 1 by norm_num,one_smul,add_sub_cancel]

@[simp] theorem read_foot (i : Fin 5) (p : Plane) : read i (foot i p) = p := by
  rw [read,foot,add_sub_cancel_left,smul_smul,show (100:ℝ)*(1/100) = 1 by norm_num,one_smul]

theorem read_chart (i : Fin 5) : Chart (read i) :=
  Chart.of_inverse (r := foot i) (by unfold read; fun_prop) (by unfold foot; fun_prop) (foot_read i)

theorem foot_chart (i : Fin 5) : Chart (foot i) :=
  Chart.of_inverse (r := read i) (by unfold foot; fun_prop) (read_chart i).smooth (read_foot i)

theorem site_horizontal (h : site i u) : |u 0 - z i| ≤ 1/20 := by
  have he := (WallSwitch.abs_plane (read i u)).1.trans (le_of_lt h)
  change |(100:ℝ)*(u 0 - z i)| ≤ 4 at he
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100)] at he
  linarith

theorem site_disjoint (hi : site i u) (hj : site j u) : i = j := by
  have h1 := abs_le.mp (site_horizontal hi)
  have h2 := abs_le.mp (site_horizontal hj)
  rcases lt_trichotomy i j with h|h|h
  · linarith [TestSpheres.z_gap h]
  · exact h
  · linarith [TestSpheres.z_gap h]

theorem tag_some : tag u = some i ↔ site i u := by
  classical
  unfold tag
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun hi => site_disjoint h.choose_spec hi⟩
  · rename_i h
    exact iff_of_false (by simp) (fun hi => h ⟨i,hi⟩)

theorem tag_none : tag u = none ↔ ∀ i, 4 ≤ ‖read i u‖ := by
  classical
  unfold tag
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact iff_of_false (by simp) (fun he => not_le.mpr hi (he i))
  · rename_i h
    exact iff_of_true rfl (fun i => le_of_not_gt fun he => h ⟨i,he⟩)

theorem tag_foot (i : Fin 5) (hp : ‖p‖ < 4) : tag (foot i p) = some i :=
  tag_some.mpr (by rw [site,read_foot]; exact hp)

theorem assembly_foot (R s : Values) (b : Signs) (i : Fin 5) (hp : ‖p‖ < 4) :
    assembly R s b (foot i p) = arm i (b i) (R i) (s i) p := by
  rw [assembly,tag_foot i hp,dispatch]
  simp only [read_foot]

theorem assembly_site (R s : Values) (b : Signs) (h : site i u) :
    assembly R s b u = arm i (b i) (R i) (s i) (read i u) := by
  rw [assembly,tag_some.mpr h,dispatch]

theorem assembly_old (R s : Values) (b : Signs) (h : tag u = none) :
    assembly R s b u = wall u := by rw [assembly,h,dispatch]

theorem inactive_site (R : Values) (b : Signs) (h : site i u) (hs : s i = 0) :
    assembly R s b u = wall u := by
  rw [assembly_site R s b h,hs,arm_zero _ _ _ (le_of_lt h)]
  exact congrArg wall (foot_read i u)

theorem assembly_zero (R : Values) (b : Signs) : assembly R 0 b = wall := by
  funext u
  cases h : tag u with
  | none => exact assembly_old _ _ _ h
  | some i => exact inactive_site R b (tag_some.mp h) rfl

theorem site_bound (h : site i u) : ‖u‖ ≤ 40 := by
  have hb : ‖base i‖ ≤ 30 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [plane_norm]
    change (z i)^2 + ((z i)^2)^2 ≤ (30:ℝ)^2
    fin_cases i <;> norm_num [z]
  calc
    _ = ‖foot i (read i u)‖ := by rw [foot_read]
    _ ≤ ‖base i‖ + ‖(1/100:ℝ) • read i u‖ := norm_add_le _ _
    _ ≤ 40 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/100)]
      unfold site at h
      linarith

theorem assembly_outer (R s : Values) (b : Signs) (h : 40 < ‖u‖) :
    assembly R s b u = wall u := by
  cases he : tag u with
  | none => exact assembly_old _ _ _ he
  | some i => exact (h.not_ge (site_bound (tag_some.mp he))).elim

theorem Valid.support (h : Valid R s) (b : Signs) (u : Plane)
    (he : assembly R s b u ≠ wall u) :
    ‖u‖ ≤ 40 ∧ distSq 0 (assembly R s b u) ≤ 3000^2 := by
  cases ht : tag u with
  | none => exact (he (assembly_old _ _ _ ht)).elim
  | some i =>
    have hs := tag_some.mp ht
    rw [assembly_site _ _ _ hs]
    exact ⟨site_bound hs,arm_bound i (b i) (h.radius i) (h.weight i) (le_of_lt hs)⟩

theorem assembly_near_none (h : tag u = none) :
    ∀ᶠ p in 𝓝 u, ∀ R s b, assembly R s b p = wall p := by
  have ht : ∀ᶠ p in 𝓝 u, ∀ i, 7/2 < ‖read i p‖ := by
    rw [eventually_all]
    intro i
    exact continuousAt_const.eventually_lt (read_chart i).smooth.continuous.continuousAt.norm
      (by linarith [(tag_none.mp h) i])
  filter_upwards [ht] with p hp R s b
  cases he : tag p with
  | none => exact assembly_old _ _ _ he
  | some i =>
    have hi := tag_some.mp he
    rw [assembly_site _ _ _ hi,arm_flat _ _ _ _ (le_of_lt hi) (hp i).le]
    exact congrArg wall (foot_read i p)

theorem assembly_near_site (h : site i u) :
    ∀ᶠ p in 𝓝 u, ∀ R s b, assembly R s b p = arm i (b i) (R i) (s i) (read i p) := by
  have hh : ∀ᶠ p in 𝓝 u, ‖read i p‖ < 4 :=
    (read_chart i).smooth.continuous.continuousAt.norm.eventually_lt continuousAt_const h
  exact hh.mono fun _ hp R s b => assembly_site R s b hp

theorem Valid.rank (h : Valid R s) (b : Signs) (u : Plane) :
    Function.Injective (fderiv ℝ (assembly R s b) u) := by
  cases ht : tag u with
  | none =>
    have he : assembly R s b =ᶠ[𝓝 u] wall :=
      (assembly_near_none ht).mono fun _ hh => hh _ _ _
    rw [he.fderiv_eq]
    exact WallSwitch.wall_chart.rank _
  | some i =>
    have hi := tag_some.mp ht
    have he : assembly R s b =ᶠ[𝓝 u] arm i (b i) (R i) (s i) ∘ read i :=
      (assembly_near_site hi).mono fun _ hh => hh _ _ _
    rw [he.fderiv_eq]
    have hf : ContDiffAt ℝ ∞ (arm i (b i) (R i) (s i)) (read i u) :=
      (arm_joint i (b i) (R i) (s i) (le_of_lt hi)).comp (read i u)
        (f := fun p => (R i,s i,p)) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    exact WallSwitch.rank_comp (read_chart i).smooth.contDiffAt hf ((read_chart i).rank u)
      (arm_rank _ _ (h.radius i) (h.weight i) (le_of_lt hi))

theorem assembly_smooth {R s : ℝ → Values} (hR : ∀ i, ContDiff ℝ ∞ (fun t => R t i))
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => s t i)) (b : Signs) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => assembly (R z.1) (s z.1) b z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,u⟩
  cases ht : tag u with
  | none =>
    have hc : ContDiff ℝ ∞ (fun z : ℝ × Plane => wall z.2) := wall.contDiff.comp contDiff_snd
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (t,u)).eventually (assembly_near_none ht)] with z hz
    exact hz _ _ _
  | some i =>
    have hi := tag_some.mp ht
    have hc := (arm_joint i (b i) (R t i) (s t i) (le_of_lt hi)).comp (t,u)
      (f := fun z : ℝ × Plane => (R z.1 i,s z.1 i,read i z.2))
      (((hR i).contDiffAt.comp _ contDiffAt_fst).prodMk
        (((hs i).contDiffAt.comp _ contDiffAt_fst).prodMk
          ((read_chart i).smooth.contDiffAt.comp _ contDiffAt_snd)))
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (t,u)).eventually (assembly_near_site hi)] with z hz
    exact hz _ _ _

theorem Valid.same_tag (h : Valid R s) (he : assembly R s b u = assembly R s b v)
    (ht : tag u = tag v) : u = v := by
  cases hi : tag v with
  | none =>
    rw [assembly_old _ _ _ (ht.trans hi),assembly_old _ _ _ hi] at he
    exact WallSwitch.wall_chart.inj he
  | some i =>
    have hu := tag_some.mp (ht.trans hi)
    have hv := tag_some.mp hi
    rw [assembly_site _ _ _ hu,assembly_site _ _ _ hv] at he
    exact (read_chart i).inj (arm_injective i (b i) (h.radius i) (h.weight i)
      (mem_closedBall_zero_iff.mpr (le_of_lt hu)) (mem_closedBall_zero_iff.mpr (le_of_lt hv)) he)

end Mount
