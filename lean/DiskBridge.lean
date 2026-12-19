import LocalMove
import Profile
import Mathlib.Tactic.FinCases

/-!
# Retained disks in fixed spatial coordinates

The source of each retained patch is a fixed Euclidean plane. The graph
center moves across that plane. At full height the cap is rounded inside
a fixed rim. Outside the rim the parametrization agrees with the initial
plane. The scalar relations from Graph and the labeled-source theorem
from LocalMove are applied to these very same maps.

Input consists of a smooth cutoff, three RoundEnd meridians with prescribed
rim depth, and (only for the exclusion theorem) an injective fourth patch
with image in the explicitly specified fourth-piece regions.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
open MarkedProfile
open FixedFoot (Point)
namespace MarkedDisks

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Extension
variable {m : Meridian} {a b B t ρ η j : ℝ}

/-- Keep the source parameter, and continue horizontally beyond the rim. -/
def extend (m : Meridian) (b : ℝ) : Meridian where
  R t := if t ≤ b then m.R t else t
  w t := if t ≤ b then m.w t else m.w b

theorem extend_inside (m : Meridian) (h : t ≤ b) :
    (extend m b).R t = m.R t ∧ (extend m b).w t = m.w t := by
  simp [extend, h]

theorem extend_outside (h : Profile m a b) (ht : b ≤ t) :
    (extend m b).R t = t ∧ (extend m b).w t = m.w b := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp [extend, h.collar.self_of_nhds.1]
  · simp [extend, ht.not_ge]

/-- The collar handles the seam, including derivatives at the rim. -/
theorem extend_near (h : Profile m a b) (ht : t ≤ b) :
    (extend m b).R =ᶠ[𝓝 t] m.R ∧ (extend m b).w =ᶠ[𝓝 t] m.w := by
  have H : ∀ᶠ u in 𝓝 t, (extend m b).R u = m.R u ∧ (extend m b).w u = m.w u := by
    rcases ht.lt_or_eq with ht | ht
    · filter_upwards [gt_mem_nhds ht] with u hu using extend_inside m hu.le
    · subst t
      filter_upwards [h.collar] with u hu
      by_cases hu' : u ≤ b
      · exact extend_inside m hu'
      · simp [extend, hu', hu.1, hu.2]
  exact ⟨H.mono (fun _ hu => hu.1), H.mono (fun _ hu => hu.2)⟩

theorem extend_regular (h : Profile m a b) (B : ℝ) : Regular (extend m b) B := by
  have aux (t : ℝ) (ht : 0 ≤ t) :
      ContDiffAt ℝ ∞ (extend m b).R t ∧ ContDiffAt ℝ ∞ (extend m b).w t ∧
        Forward (deriv (extend m b).w t) (deriv (extend m b).R t) := by
    rcases le_or_gt t b with ht' | ht'
    · obtain ⟨hR, hw⟩ := extend_near h ht'
      exact ⟨(h.radius _ ⟨ht, ht'⟩).congr_of_eventuallyEq hR,
        (h.depth _ ⟨ht, ht'⟩).congr_of_eventuallyEq hw,
        by rw [hR.deriv_eq, hw.deriv_eq]; exact h.velocity _ ⟨ht, ht'⟩⟩
    · have hR : (extend m b).R =ᶠ[𝓝 t] id := by
        filter_upwards [lt_mem_nhds ht'] with u hu using (extend_outside h hu.le).1
      have hw : (extend m b).w =ᶠ[𝓝 t] fun _ => m.w b := by
        filter_upwards [lt_mem_nhds ht'] with u hu using (extend_outside h hu.le).2
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hR,
        contDiffAt_const.congr_of_eventuallyEq hw,
        by rw [hR.deriv_eq, hw.deriv_eq, deriv_const', deriv_id]; simp [Forward]⟩
  exact ⟨fun t ht => (aux t ht.1).1, fun t ht => (aux t ht.1).2.1,
    fun t ht => (aux t ht.1).2.2⟩

theorem extend_profile (h : Profile m a b) (hB : b ≤ B) : Profile (extend m b) a B := by
  refine ⟨extend_regular h B, h.inner, h.outer.trans_le hB,
    (extend_inside m (h.inner.trans h.outer).le).2.trans h.pole, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, hcap⟩ := h.polar
    refine ⟨φ, hφ, fun t ht => ?_⟩
    obtain ⟨hR, hw⟩ := extend_inside m (ht.2.trans h.outer.le)
    exact ⟨hR.trans (hcap t ht).1, hw.trans (hcap t ht).2⟩
  · intro t ht
    rcases lt_or_ge t b with h' | h'
    · rw [(extend_inside m h'.le).1]
      obtain ⟨hl, hu⟩ := h.bounds t ⟨ht.1, h'⟩
      exact ⟨hl, hu.trans_le hB⟩
    rw [(extend_outside h h').1]
    exact ht
  · rw [(extend_outside h hB).2]
    rcases hB.eq_or_lt with he | hl
    · subst B
      filter_upwards [h.collar] with u hu
      rcases le_total u b with hb | hb
      · obtain ⟨hR, hw⟩ := extend_inside m hb
        exact ⟨hR.trans hu.1, hw.trans hu.2⟩
      · exact extend_outside h hb
    · filter_upwards [lt_mem_nhds hl] with u hu using extend_outside h hu.le

def tip (h : RoundEnd m ρ η j b) : MarkedGraph.Tip ρ where
  radius := (extend m b).R
  depth := (extend m b).w
  radial t ht := by
    rcases ht.eq_or_lt with ht | ht
    · subst t
      exact (extend_profile h.profile le_rfl).radius_zero.ge
    exact ((extend_profile h.profile (le_max_left b t)).radius_pos
      ⟨ht, le_max_right _ _⟩).le
  increasing := by
    intro u hu v hv huv
    exact (extend_regular h.profile v).monotone ⟨hu, huv⟩ ⟨hv, le_rfl⟩ huv
  common t ht ht' := by
    obtain ⟨hR, hw⟩ := extend_inside m (ht'.trans h.profile.outer.le)
    exact ⟨hR.trans (h.cap t ⟨ht, ht'⟩).1, hw.trans (h.cap t ⟨ht, ht'⟩).2⟩

theorem tip_upper (h : RoundEnd m ρ η j b) (ht : 0 ≤ t) :
    (tip h).depth t ≤ m.w b := by
  change (extend m b).w t ≤ _
  rcases le_total t b with ht' | ht'
  · rw [(extend_inside m ht').2]
    exact h.monotone ⟨ht, ht'⟩ ⟨ht.trans ht', le_rfl⟩ ht'
  · exact (extend_outside h.profile ht').2.le

def cutoff {ψ : ℝ → ℝ} (h : Cutoff ψ) : MarkedGraph.Cutoff where
  ψ := ψ
  plateau q _ hq := h.plateau q hq
  decreasing := h.decreasing.antitoneOn _

theorem cutoff_nonneg {ψ : ℝ → ℝ} (h : Cutoff ψ) (q : ℝ) :
    0 ≤ (cutoff h).ψ q := by
  change 0 ≤ ψ q
  rw [← h.outside (max 1 q) (le_max_left _ _)]
  exact h.decreasing (le_max_right _ _)

/-- An explicit possible choice, independent of the endpoint data. -/
def standardCut (q : ℝ) : ℝ := Real.smoothTransition ((1 - q) * (4 / 3))

theorem standardCut_valid : Cutoff standardCut := by
  refine ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).mul contDiff_const), ?_, ?_, ?_⟩
  · intro u v huv
    exact Real.smoothTransition.monotone (by linarith : (1 - v) * (4 / 3) ≤ (1 - u) * (4 / 3))
  · intro q hq
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

end Extension

/-- The first coordinate is axial. The other two follow the order used
in the three clauses of FixedFoot.Covers. -/
def place : Fin 3 → ℝ → ℝ → ℝ → Point
  | 0, x, y, z => (x,y,z)
  | 1, x, y, z => (y,x,z)
  | 2, x, y, z => (y,z,x)

def frame (i : Fin 3) : Plane × ℝ →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => place i (-q.2) (q.1 0) (q.1 1)
    map_add' := by
      intro p q
      fin_cases i <;> simp [place, add_comm]
    map_smul' := by
      intro c p
      fin_cases i <;> simp [place]
  }

theorem frame_injective (i : Fin 3) : Function.Injective (frame i) := by
  intro p q he
  change place i (-p.2) (p.1 0) (p.1 1) = place i (-q.2) (q.1 0) (q.1 1) at he
  have H : p.2 = q.2 ∧ p.1 0 = q.1 0 ∧ p.1 1 = q.1 1 := by
    fin_cases i <;> simp [place] at he <;> exact ⟨by tauto, by tauto, by tauto⟩
  refine Prod.ext ?_ H.1
  ext k
  fin_cases k
  · exact H.2.1
  · exact H.2.2

def center : ℝ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => WithLp.toLp 2 (fun _ => s)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

@[simp] theorem center_apply (s : ℝ) (k : Fin 2) : center s k = s := rfl

def pole (s : ℝ) : Point := (s,s,s)

theorem frame_place (i : Fin 3) (s : ℝ) (q : Plane × ℝ) :
    pole s + frame i q = place i (s - q.2) (s + q.1 0) (s + q.1 1) := by
  change pole s + place i (-q.2) (q.1 0) (q.1 1) = _
  fin_cases i <;> simp [pole, place, sub_eq_add_neg]

theorem plane_norm (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- A fixed source parametrization. The pole has moving preimage (s,s). -/
def disk (i : Fin 3) (s : ℝ) (m : Meridian) (p : Plane) : Point :=
  pole s + frame i (revolve m (p - center s))

theorem disk_place (i : Fin 3) (s : ℝ) (m : Meridian) (p : Plane) :
    let q := revolve m (p - center s)
    disk i s m p = place i (s - q.2) (s + q.1 0) (s + q.1 1) :=
  frame_place i s _

def original (i : Fin 3) (p : Plane) : Point := place i 0 (p 0) (p 1)

section Parametrization
variable {m : Meridian} {a B s : ℝ} {p : Plane} {i : Fin 3}

theorem disk_inj (h : Profile m a B) {q : Plane} (hp : ‖p - center s‖ ≤ B)
    (hq : ‖q - center s‖ ≤ B) (he : disk i s m p = disk i s m q) : p = q := by
  have hrev := frame_injective i (add_left_cancel he)
  exact sub_left_inj.mp (h.disk_injective (mem_closedBall_zero_iff.mpr hp)
    (mem_closedBall_zero_iff.mpr hq) hrev)

theorem disk_deriv (h : Profile m a B) (hp : ‖p - center s‖ ≤ B) (i : Fin 3) (v : Plane) :
    fderiv ℝ (disk i s m) p v = frame i (fderiv ℝ (revolve m) (p - center s) v) := by
  have hd := (h.smooth hp).differentiableAt (by simp)
  have ht := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const (center s)
  have hr := hd.hasFDerivAt.comp p ht
  exact congrArg (fun d : Plane →L[ℝ] Point => d v)
    (((frame i).hasFDerivAt.comp p hr).const_add (pole s)).fderiv

theorem disk_full_rank (h : Profile m a B) (hp : ‖p - center s‖ ≤ B) (i : Fin 3) :
    Function.Injective (fderiv ℝ (disk i s m) p) := by
  intro v w he
  rw [disk_deriv h hp, disk_deriv h hp] at he
  exact h.full_rank hp (frame_injective i he)

theorem disk_pole (h : Profile m a B) (i : Fin 3) (s : ℝ) :
    disk i s m (center s) = pole s ∧
    ∀ v, fderiv ℝ (disk i s m) (center s) v = original i v := by
  constructor
  · have he : revolve m (0 : Plane) = 0 := by simp [revolve, h.pole]
    simp [disk, he]
  intro v
  have hp : ‖center s - center s‖ ≤ B := by simpa using (h.inner.trans h.outer).le
  rw [disk_deriv h hp, sub_self, h.pole_deriv]
  change place i (-(0 : ℝ)) (v 0) (v 1) = _
  rw [neg_zero]
  rfl

theorem disk_graph (i : Fin 3) (ψ : ℝ → ℝ) (r s : ℝ) (p : Plane) :
    disk i s (graph ψ r s) p =
      place i (s * ψ (‖p - center s‖ ^ 2 / r ^ 2)) (p 0) (p 1) := by
  have hR : (revolve (graph ψ r s) (p - center s)).1 = p - center s :=
    radial_identity rfl
  rw [disk_place]
  dsimp only
  rw [hR]
  simp [graph, revolve]

theorem disk_flat (hR : m.R ‖p - center s‖ = ‖p - center s‖)
    (hw : m.w ‖p - center s‖ = s) (i : Fin 3) :
    disk i s m p = original i p := by
  rw [disk_place]
  dsimp only
  rw [radial_identity hR]
  simp [original, revolve, hw]

end Parametrization

/-- The three tips may have different widths, elbows and meridians. -/
structure Family (L : ℝ) where
  positive : 0 < L
  ψ : ℝ → ℝ
  cut : Cutoff ψ
  m : Fin 3 → Meridian
  η : Fin 3 → ℝ
  j : Fin 3 → ℝ
  round : ∀ i, RoundEnd (m i) (L / 100) (η i) (j i) (2 * (L / 10))
  height : ∀ i, (m i).w (2 * (L / 10)) = L

/-- The graph runs at arbitrary height in [0,L]. Rounding begins at L. -/
structure Active (L s τ : ℝ) : Prop where
  height : s ∈ Icc 0 L
  time : τ ∈ Icc (0 : ℝ) 1
  stages : τ = 0 ∨ s = L

variable {L s τ B : ℝ}

theorem moving (hs : s ∈ Icc 0 L) : Active L s 0 :=
  ⟨hs, ⟨le_rfl, zero_le_one⟩, .inl rfl⟩

theorem rounding (hL : 0 < L) (ht : τ ∈ Icc (0 : ℝ) 1) : Active L L τ :=
  ⟨⟨hL.le, le_rfl⟩, ht, .inr rfl⟩

namespace Family
variable (D : Family L)

/-- The same formula parametrizes both stages. -/
def arc (s τ : ℝ) (i : Fin 3) : Meridian :=
  blend τ (graph D.ψ (L / 10) s) (extend (D.m i) (2 * (L / 10)))

def patch (s τ : ℝ) (i : Fin 3) : Plane → Point := disk i s (D.arc s τ i)

def relation (s τ : ℝ) (i : Fin 3) : ℝ → ℝ → Prop :=
  if τ = 0 then MarkedGraph.graph (cutoff D.cut) (L / 10) s
  else MarkedGraph.rounded (cutoff D.cut) (L / 10) s τ (tip (D.round i))

theorem motion (h : Active L s τ) (i : Fin 3) :
    FixedFoot.Motion (L / 100) s (D.relation s τ i) := by
  have hr : L / 100 ≤ 2 * (L / 10) := by linarith [D.positive]
  unfold relation
  split
  · exact .moving _ hr h.height.1 (fun q _ => cutoff_nonneg D.cut q)
  · rename_i hτ
    have he := h.stages.resolve_left hτ
    exact .rounding _ _ hr h.height.1 h.time.1 h.time.2
      (fun q _ => cutoff_nonneg D.cut q) (fun t ht =>
        (tip_upper (D.round i) ht).trans_eq ((D.height i).trans he.symm))

theorem arc_profile (h : Active L s τ) (i : Fin 3) (hB : 2 * (L / 10) ≤ B) :
    Profile (D.arc s τ i) (L / 100 / 4) B := by
  have hg := graph_profile D.cut (D.round i).profile.inner
    (by linarith [D.positive] : 2 * (L / 100 / 4) ≤ L / 10)
    (by linarith [D.positive] : L / 10 < B) h.height.1
  exact hg.blend (extend_profile (D.round i).profile hB) h.time

theorem local_profile (h : Active L s τ) (i : Fin 3) (p : Plane) :
    ∃ b, Profile (D.arc s τ i) (L / 100 / 4) b ∧ ‖p - center s‖ ≤ b :=
  ⟨_, D.arc_profile h i (le_max_left _ _), le_max_right _ _⟩

theorem patch_injective (h : Active L s τ) (i : Fin 3) :
    Function.Injective (D.patch s τ i) := by
  intro p q he
  let B := max ‖p - center s‖ ‖q - center s‖
  have hp : ‖p - center s‖ ≤ B := le_max_left _ _
  have hq : ‖q - center s‖ ≤ B := le_max_right _ _
  exact disk_inj (D.arc_profile h i (le_max_left _ B))
    (hp.trans (le_max_right _ B)) (hq.trans (le_max_right _ B)) he

theorem full_rank (h : Active L s τ) (i : Fin 3) (p : Plane) :
    Function.Injective (fderiv ℝ (D.patch s τ i) p) := by
  obtain ⟨_, hm, hp⟩ := D.local_profile h i p
  exact disk_full_rank hm hp i

theorem marked (h : Active L s τ) (i : Fin 3) :
    D.patch s τ i (center s) = pole s ∧
    ∀ v, fderiv ℝ (D.patch s τ i) (center s) v = original i v :=
  disk_pole (D.arc_profile h i le_rfl) i s

theorem start_arc (s : ℝ) (i : Fin 3) :
    D.arc s 0 i = graph D.ψ (L / 10) s := by
  simp [arc, blend, mix, graph]
  rfl

theorem end_arc (i : Fin 3) :
    D.arc L 1 i = extend (D.m i) (2 * (L / 10)) := by
  simp [arc, blend, mix, extend]

theorem graph_formula (s : ℝ) (i : Fin 3) (p : Plane) :
    D.patch s 0 i p =
      place i (s * D.ψ (‖p - center s‖ ^ 2 / (L / 10) ^ 2)) (p 0) (p 1) := by
  rw [patch, D.start_arc, disk_graph]

theorem initial (i : Fin 3) : D.patch 0 0 i = original i := by
  funext p
  simp [D.graph_formula, original]

theorem terminal (i : Fin 3) (p : Plane) (hp : ‖p - center L‖ ≤ 2 * (L / 10)) :
    D.patch L 1 i p = disk i L (D.m i) p := by
  obtain ⟨hR, hw⟩ := extend_inside (D.m i) hp
  simp [patch, D.end_arc, disk, revolve, scale, hR, hw]

/-- An actual spatial point has exactly the signed depth and squared
transverse radius used in its incidence relation. -/
theorem radial_relation (h : Active L s τ) (i : Fin 3) (p : Plane) :
    let q := revolve (D.arc s τ i) (p - center s)
    D.relation s τ i q.2 (‖q.1‖ ^ 2) := by
  obtain ⟨_, hm, hp⟩ := D.local_profile h i p
  dsimp only
  rw [hm.image_radius hp]
  change D.relation s τ i ((D.arc s τ i).w _) _
  unfold relation
  split
  · rename_i ht
    subst τ
    rw [D.start_arc]
    rfl
  · exact ⟨‖p - center s‖, norm_nonneg _, rfl, rfl⟩

theorem incidence (h : Active L s τ) (i : Fin 3) (p : Plane) (ε : ℝ) :
    let X := D.patch s τ i p
    FixedFoot.Covers L s ε (D.relation s τ 0) (D.relation s τ 1) (D.relation s τ 2)
      X.1 X.2.1 X.2.2 i.castSucc := by
  let q := revolve (D.arc s τ i) (p - center s)
  have hw : s - (s - q.2) = q.2 := by ring
  have hQ : (s - (s + q.1 0)) ^ 2 + (s - (s + q.1 1)) ^ 2 = ‖q.1‖ ^ 2 := by
    rw [plane_norm]
    ring
  dsimp only [patch]
  rw [disk_place]
  let X := place i (s - q.2) (s + q.1 0) (s + q.1 1)
  change FixedFoot.Covers L s ε _ _ _ X.1 X.2.1 X.2.2 i.castSucc
  have hr : D.relation s τ i (s - (s - q.2))
      ((s - (s + q.1 0)) ^ 2 + (s - (s + q.1 1)) ^ 2) := by
    rw [hw,hQ]
    exact D.radial_relation h i p
  fin_cases i <;> exact hr

theorem smooth_end (i : Fin 3) :
    ContDiff ℝ ∞ (revolve (extend (D.m i) (2 * (L / 10))) : Plane → Plane × ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (extend_profile (D.round i).profile (le_max_left _ ‖p‖)).smooth (le_max_right _ _)

/-- Joint smoothness under any smooth choice of height and blend parameter.
The parameter need not obey the stage constraints for this assertion. -/
theorem joint (i : Fin 3) {S T : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => D.patch (S z.1) (T z.1) i z.2) := by
  let u := fun z : ℝ × Plane => z.2 - center (S z.1)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Plane => S z.1) := hS.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Plane => T z.1) := hT.comp contDiff_fst
  have hu : ContDiff ℝ ∞ u := contDiff_snd.sub (center.contDiff.comp hs)
  have hg : ContDiff ℝ ∞
      (fun z : ℝ × Plane => revolve (graph D.ψ (L / 10) (S z.1)) (u z)) := by
    have he (z : ℝ × Plane) :
        revolve (graph D.ψ (L / 10) (S z.1)) (u z) =
          (u z, S z.1 - S z.1 * D.ψ (‖u z‖ ^ 2 / (L / 10) ^ 2)) :=
      Prod.ext (radial_identity rfl) rfl
    simp_rw [he]
    exact hu.prodMk (hs.sub (hs.mul (D.cut.smooth.comp
      (((contDiff_norm_sq ℝ).comp hu).div_const ((L / 10) ^ 2)))))
  have hr := (D.smooth_end i).comp hu
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Plane => pole (S z.1)) :=
    hs.prodMk (hs.prodMk hs)
  have hb : ContDiff ℝ ∞
      (fun z : ℝ × Plane => revolve (D.arc (S z.1) (T z.1) i) (u z)) := by
    simp_rw [arc, revolve_blend]
    exact ((contDiff_const.sub ht).smul hg).add (ht.smul hr)
  exact hp.add ((frame i).contDiff.comp hb)

theorem smooth (s τ : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (D.patch s τ i) := by
  have H := D.joint i (S := fun _ => s) (T := fun _ => τ) contDiff_const contDiff_const
  have hp : ContDiff ℝ ∞ (fun p : Plane => ((0 : ℝ),p)) := contDiff_const.prodMk contDiff_id
  have hc := H.comp hp
  exact hc

theorem closed_disk (h : Active L s τ) (i : Fin 3) (c : Plane) (b : ℝ) :
    IsClosedEmbedding ((closedBall c b).domRestrict (D.patch s τ i)) := by
  have hc := (D.smooth s τ i).continuous.continuousOn (s := closedBall c b)
  exact (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
    (injOn_iff_injective.mp (D.patch_injective h i).injOn)

/-- Both endpoints agree on a two-sided collar of the rim. -/
theorem collar (i : Fin 3) :
    ∀ᶠ t in 𝓝 (2 * (L / 10)), ∀ s τ, Active L s τ →
      (D.arc s τ i).R t = t ∧ (D.arc s τ i).w t = s := by
  have hr : 0 < L / 10 := by linarith [D.positive]
  have hm := extend_profile (D.round i).profile le_rfl
  filter_upwards [hm.collar, lt_mem_nhds (show L / 10 < 2 * (L / 10) by linarith)] with t hm' ht
  intro s τ h
  have hu : 1 ≤ t ^ 2 / (L / 10) ^ 2 :=
    (one_le_div (sq_pos_of_pos hr)).mpr ((sq_le_sq₀ hr.le (hr.trans ht).le).mpr ht.le)
  have hw := hm'.2.trans ((extend_inside _ le_rfl).2.trans (D.height i))
  rcases h.stages with he | he
  · subst τ
    simp [D.start_arc, graph, D.cut.outside _ hu]
  · subst s
    simp [arc, blend, graph, hm'.1, hw, D.cut.outside _ hu]

theorem fixed (h : Active L s τ) (i : Fin 3) {p : Plane}
    (hp : 2 * (L / 10) ≤ ‖p - center s‖) : D.patch s τ i p = original i p := by
  have hr : 0 < L / 10 := by linarith [D.positive]
  have hu : 1 ≤ ‖p - center s‖ ^ 2 / (L / 10) ^ 2 :=
    (one_le_div (sq_pos_of_pos hr)).mpr
      ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr (by linarith))
  rcases h.stages with he | he
  · subst τ
    simp [D.graph_formula, original, D.cut.outside _ hu]
  · subst s
    obtain ⟨hR, hw⟩ := extend_outside (D.round i).profile hp
    apply disk_flat <;> simp [arc, blend, graph, hR, hw, D.height, D.cut.outside _ hu]

theorem fixed_near_rim (h : Active L s τ) (i : Fin 3) {p : Plane}
    (hp : ‖p - center s‖ = 2 * (L / 10)) :
    D.patch s τ i =ᶠ[𝓝 p] original i := by
  have hc := D.collar i
  rw [← hp] at hc
  have hn : ContinuousAt (fun p : Plane => ‖p - center s‖) p :=
    (continuous_id.sub continuous_const).norm.continuousAt
  filter_upwards [hn.eventually hc] with q hq
  exact disk_flat (hq s τ h).1 (hq s τ h).2 i

/-- The only triple near the moving mark is realized by the three
specified source centers. -/
theorem isolated (h : Active L s τ) {x y z : ℝ}
    (hs : (x - s) ^ 2 + (y - s) ^ 2 + (z - s) ^ 2 ≤ (L / 100 / 64) ^ 2) :
    (∀ i, (x,y,z) ∈ range (D.patch s τ i)) ↔ (x,y,z) = pole s := by
  constructor
  · intro H
    have C (i : Fin 3) : FixedFoot.Covers L s 0
        (D.relation s τ 0) (D.relation s τ 1) (D.relation s τ 2) x y z i.castSucc := by
      obtain ⟨p, hp⟩ := H i
      have hC := D.incidence h i p 0
      rw [hp] at hC
      exact hC
    obtain ⟨rfl, rfl, rfl⟩ := MarkedGraph.isolated (by linarith [D.positive] : 0 < L / 100)
      (D.motion h 0).stage (D.motion h 1).stage (D.motion h 2).stage
      (x := x) (y := y) (z := z) (s := s) ⟨C 0, C 1, C 2⟩ hs
    rfl
  · intro he i
    exact ⟨center s, (D.marked h i).1.trans he.symm⟩

end Family

/-- Label the three fixed parameter planes and any fourth source. -/
abbrev Source (A : Type*) := (Fin 3 × Plane) ⊕ A

variable {A : Type*} {ε : ℝ}

def label : Source A → Fin 4
  | .inl (i, _) => i.castSucc
  | .inr _ => Fin.last 3

structure FourthOK (L s ε : ℝ) (g : A → Point) : Prop where
  injective : Function.Injective g
  enclosed : ∀ a, MarkedClearance.Fourth L s (L / 10000) ε (g a).1 (g a).2.1 (g a).2.2

namespace Family
variable (D : Family L) {g : A → Point}

def union (s τ : ℝ) (g : A → Point) : Source A → Point
  | .inl (i,p) => D.patch s τ i p
  | .inr a => g a

theorem same_sheet (h : Active L s τ) (hg : Function.Injective g) (a b : Source A)
    (hl : label a = label b) (he : D.union s τ g a = D.union s τ g b) : a = b := by
  rcases a with ⟨i,p⟩ | a <;> rcases b with ⟨j,q⟩ | b
  · have hij := Fin.castSucc_injective 3 (show i.castSucc = j.castSucc from hl)
    subst j
    have hpq := D.patch_injective h i (show D.patch s τ i p = D.patch s τ i q from he)
    rw [hpq]
  · exact (Fin.castSucc_ne_last i hl).elim
  · exact (Fin.castSucc_ne_last j hl.symm).elim
  · exact congrArg Sum.inr (hg he)

theorem covers (h : Active L s τ) (hg : FourthOK L s ε g) (a : Source A) :
    let X := D.union s τ g a
    FixedFoot.Covers L s ε (D.relation s τ 0) (D.relation s τ 1) (D.relation s τ 2)
      X.1 X.2.1 X.2.2 (label a) := by
  rcases a with ⟨i,p⟩ | a
  · exact D.incidence h i p ε
  · exact hg.enclosed a

/-- A single labeled source, with no incidence or injectivity assumptions
on the three retained disks. The full planes include their static exteriors. -/
theorem no_four_preimages (h : Active L s τ)
    (he : ε ∈ Icc 0 (L / 1000000)) (hg : FourthOK L s ε g)
    (points : Fin 4 → Source A) (diff : Function.Injective points) (X : Point) :
    ¬ ∀ i, D.union s τ g (points i) = X :=
  FixedFoot.no_four_preimages label (D.union s τ g) D.positive h.height.2 he.1 he.2
    (D.motion h 0) (D.motion h 1) (D.motion h 2)
    (D.same_sheet h hg.injective) (D.covers h hg) points diff
    (x := X.1) (y := X.2.1) (z := X.2.2)

end Family

/-- Use the Euclidean squared distance in spatial coordinates, regardless
of the product norm on Point. -/
def normSq (X : Point) : ℝ := X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2

theorem normSq_place (i : Fin 3) (x y z : ℝ) :
    normSq (place i x y z) = x ^ 2 + y ^ 2 + z ^ 2 := by
  fin_cases i <;> simp [normSq, place] <;> ring

theorem normSq_original (i : Fin 3) (p : Plane) : normSq (original i p) = ‖p‖ ^ 2 := by
  simp [original, normSq_place, plane_norm]

theorem support_bound (hL : 0 < L) (hs : s ∈ Icc 0 L) (i : Fin 3)
    {x : ℝ} (hx : x ∈ Icc 0 s) {p : Plane} (hp : ‖p‖ ≤ 2 * (L / 10)) :
    normSq (place i x (s + p 0) (s + p 1)) < (2 * L) ^ 2 := by
  have hc (k : Fin 2) : (s + p k) ^ 2 ≤ (L + 2 * (L / 10)) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (show 0 < L + 2 * (L / 10) by linarith)]
    have hk := (PiLp.norm_apply_le p k).trans hp
    rw [Real.norm_eq_abs] at hk
    exact (abs_add_le s (p k)).trans (add_le_add (by rw [abs_of_nonneg hs.1]; exact hs.2) hk)
  have hx' := (sq_le_sq₀ hx.1 hL.le).mpr (hx.2.trans hs.2)
  rw [normSq_place]
  linarith [hc 0, hc 1, sq_pos_of_pos hL]

namespace Family
variable (D : Family L)

/-- A source point that changes position and its image are both in
the open ball of radius 2L. This gives a common fixed source boundary. -/
theorem support (h : Active L s τ) (i : Fin 3) (p : Plane)
    (hx : D.patch s τ i p ≠ original i p) :
    ‖p‖ < 2 * L ∧ normSq (D.patch s τ i p) < (2 * L) ^ 2 := by
  have hp : ‖p - center s‖ < 2 * (L / 10) := lt_of_not_ge (fun h' => hx (D.fixed h i h'))
  have horig := support_bound D.positive h.height i ⟨le_rfl, h.height.1⟩ hp.le
  have he : place i 0 (s + (p - center s) 0) (s + (p - center s) 1) = original i p := by
    simp [original]
  rw [he, normSq_original] at horig
  refine ⟨(sq_lt_sq₀ (norm_nonneg _) (by linarith [D.positive] : 0 ≤ 2 * L)).mp horig, ?_⟩
  let q := revolve (D.arc s τ i) (p - center s)
  have hm := D.arc_profile h i le_rfl
  have hq : ‖q.1‖ ≤ 2 * (L / 10) := by
    dsimp only [q]
    rw [hm.image_radius hp.le]
    rcases (norm_nonneg (p - center s)).eq_or_lt with he' | ht
    · rw [← he', hm.radius_zero]
      linarith [D.positive]
    exact (hm.bounds _ ⟨ht, hp⟩).2.le
  have hrel : D.relation s τ i (s - (s - q.2)) (‖q.1‖ ^ 2) := by
    rw [sub_sub_cancel]
    exact D.radial_relation h i p
  have hbox := (D.motion h i).box (by linarith [D.positive]) (sq_nonneg _) hrel
  rw [patch, disk_place]
  exact support_bound D.positive h.height i hbox hq

theorem fixed_boundary (h : Active L s τ) (i : Fin 3) {p : Plane} (hp : 2 * L ≤ ‖p‖) :
    D.patch s τ i p = original i p := by
  by_contra hx
  exact (D.support h i p hx).1.not_ge hp

end Family

/-- Join the two stages smoothly on a single real time axis. -/
def rise (L t : ℝ) := L * Real.smoothTransition t

def turn (t : ℝ) := Real.smoothTransition (t - 1)

theorem clock_active (hL : 0 < L) (t : ℝ) : Active L (rise L t) (turn t) := by
  refine ⟨⟨mul_nonneg hL.le (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right hL.le (Real.smoothTransition.le_one _)⟩,
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  rcases le_total t 1 with ht | ht
  · exact .inl (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht))
  · exact .inr (by simp [rise, Real.smoothTransition.one_of_one_le ht])

abbrev RetainedDisk (L : ℝ) := ↥(closedBall (0 : Plane) (2 * L))
abbrev DiskSource (L : ℝ) (A : Type*) := (Fin 3 × RetainedDisk L) ⊕ A

def includeDisk : DiskSource L A → Source A
  | .inl (i,p) => .inl (i,p.val)
  | .inr a => .inr a

theorem include_injective : Function.Injective (includeDisk (L := L) (A := A)) := by
  intro x y he
  rcases x with ⟨i,p⟩ | a <;> rcases y with ⟨j,q⟩ | b <;> simp [includeDisk] at he ⊢
  · exact ⟨he.1, Subtype.ext he.2⟩
  · exact he

namespace Family
variable (D : Family L)

def movie (t : ℝ) : Fin 3 → Plane → Point := D.patch (rise L t) (turn t)

theorem movie_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => D.movie z.1 i z.2) :=
  D.joint i (S := rise L) (T := turn)
    (contDiff_const.mul Real.smoothTransition.contDiff)
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem before {t : ℝ} (ht : t ≤ 0) (i : Fin 3) : D.movie t i = original i := by
  simp [movie, rise, turn, Real.smoothTransition.zero_of_nonpos ht,
    Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0), D.initial]

theorem after {t : ℝ} (ht : 2 ≤ t) (i : Fin 3) :
    D.movie t i = disk i L (extend (D.m i) (2 * (L / 10))) := by
  simp [movie, rise, turn, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1), patch, D.end_arc]

/-- Assemble the geometric maps on three fixed closed disks and a fourth
source. There is no quotienting or identification of boundary points. -/
def assembly (s τ : ℝ) (g : A → Point) : DiskSource L A → Point :=
  D.union s τ g ∘ includeDisk

theorem assembly_no_four (h : Active L s τ) {g : A → Point}
    (he : ε ∈ Icc 0 (L / 1000000)) (hg : FourthOK L s ε g)
    (points : Fin 4 → DiskSource L A) (diff : Function.Injective points) (X : Point) :
    ¬ ∀ i, D.assembly s τ g (points i) = X :=
  D.no_four_preimages h he hg (includeDisk ∘ points) (include_injective.comp diff) X

/-- A single statement for the smooth two-stage movie. The fourth patch
may depend on time. Its embedding and motion are separate inputs, and
only injectivity and enclosure enter the four-preimage conclusion. -/
theorem extraction {g : ℝ → A → Point}
    (he : ε ∈ Icc 0 (L / 1000000)) (hg : ∀ t, FourthOK L (rise L t) ε (g t)) :
    (∀ i, ContDiff ℝ ∞ (fun z : ℝ × Plane => D.movie z.1 i z.2)) ∧
    (∀ t i, IsClosedEmbedding ((closedBall 0 (2 * L)).domRestrict (D.movie t i)) ∧
      (∀ p, Function.Injective (fderiv ℝ (D.movie t i) p)) ∧
      (D.movie t i (center (rise L t)) = pole (rise L t)) ∧
      (∀ v, fderiv ℝ (D.movie t i) (center (rise L t)) v = original i v) ∧
      (∀ p, D.movie t i p ≠ original i p →
        ‖p‖ < 2 * L ∧ normSq (D.movie t i p) < (2 * L) ^ 2)) ∧
    (∀ t (points : Fin 4 → DiskSource L A), Function.Injective points → ∀ X,
      ¬ ∀ i, D.assembly (rise L t) (turn t) (g t) (points i) = X) := by
  refine ⟨D.movie_smooth, ?_, fun t => D.assembly_no_four (clock_active D.positive t) he (hg t)⟩
  intro t i
  have h := clock_active D.positive t
  exact ⟨D.closed_disk h i 0 (2 * L), D.full_rank h i, (D.marked h i).1,
    (D.marked h i).2, D.support h i⟩

end Family

theorem revolve_surjective_fiber {m : Meridian} {a t : ℝ} (hm : Profile m a B)
    (ht : t ∈ Icc 0 B) (v : Plane) (hv : ‖v‖ ^ 2 = m.R t ^ 2) :
    ∃ p : Plane, ‖p‖ = t ∧ revolve m p = (v,m.w t) := by
  rcases ht.1.eq_or_lt with he | hpos
  · subst t
    have hz : v = 0 := by simpa [hm.radius_zero] using hv
    exact ⟨0, norm_zero, by simp [revolve, hz]⟩
  have hr := hm.radius_pos ⟨hpos, ht.2⟩
  have hv' := (sq_eq_sq₀ (norm_nonneg v) hr.le).mp hv
  have hu : ‖(t / m.R t) • v‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hr), hv', div_mul_cancel₀ _ hr.ne']
  refine ⟨_, hu, ?_⟩
  unfold revolve
  rw [hu, scale, smul_smul, div_mul_div_comm, mul_comm (m.R t) t,
    div_self (mul_pos hpos hr).ne', one_smul]

namespace Family
variable (D : Family L)

/-- The scalar relation is exact on the full plane, including on the axis
and in the horizontal extension. -/
theorem relation_iff (h : Active L s τ) (i : Fin 3) (w : ℝ) (v : Plane) :
    D.relation s τ i w (‖v‖ ^ 2) ↔
      place i (s - w) (s + v 0) (s + v 1) ∈ range (D.patch s τ i) := by
  constructor
  · intro hR
    have he : ∃ t, 0 ≤ t ∧ (D.arc s τ i).w t = w ∧ ‖v‖ ^ 2 = (D.arc s τ i).R t ^ 2 := by
      unfold relation at hR
      split at hR
      · rename_i ht
        subst τ
        rw [D.start_arc]
        exact ⟨‖v‖, norm_nonneg _, Eq.symm hR, rfl⟩
      · obtain ⟨t, ht, hw, hq⟩ := hR
        exact ⟨t, ht, hw.symm, hq⟩
    obtain ⟨t, ht, hw, hv⟩ := he
    obtain ⟨p, _, hp⟩ := revolve_surjective_fiber
      (D.arc_profile h i (le_max_left _ t)) ⟨ht, le_max_right _ _⟩ v hv
    refine ⟨p + center s, ?_⟩
    rw [patch, disk_place, add_sub_cancel_right, hp, hw]
  · rintro ⟨p,hp⟩
    let q := revolve (D.arc s τ i) (p - center s)
    rw [patch, disk_place] at hp
    change place i (s - q.2) (s + q.1 0) (s + q.1 1) = _ at hp
    have he : q.2 = w ∧ q.1 0 = v 0 ∧ q.1 1 = v 1 := by
      fin_cases i <;> simp [place] at hp <;> tauto
    rw [← he.1, plane_norm, ← he.2.1, ← he.2.2, ← plane_norm]
    exact D.radial_relation h i p

end Family

end MarkedDisks
end

#print axioms MarkedDisks.standardCut_valid
#print axioms MarkedDisks.extend_profile
#print axioms MarkedDisks.Family.motion
#print axioms MarkedDisks.Family.relation_iff
#print axioms MarkedDisks.Family.fixed_near_rim
#print axioms MarkedDisks.Family.isolated
#print axioms MarkedDisks.Family.no_four_preimages
#print axioms MarkedDisks.Family.extraction
