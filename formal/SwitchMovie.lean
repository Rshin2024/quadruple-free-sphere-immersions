import SwitchSource
import SwitchExclusion

/-!
# A smooth switch on a single fixed wall plane

Remove three open disks of the source wall and use the three explicit
finger charts there. The stationary outer annuli turn this piecewise
formula into a smooth map even along the cuts. No source point is copied.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


open ChartMovie (widthOK)

abbrev Signs := Fin 3 → ℝ
abbrev Good (k : Signs) := ∀ i, Sign (k i)
abbrev Movie := ℝ → Plane → Pt

variable {L η s τ t : ℝ} {p q : Plane} {k : Signs} {i : Fin 3}

def arm (D : Family L) (η : ℝ) (k : Signs) (s τ : ℝ) (j : Fin 4) : Plane → Pt :=
  Fin.cases (motive:=fun _ => Plane → Pt) (axial D s τ)
    (fun i => finger L η (k i) i s ∘ locate L i) j

def joined (D : Family L) (η : ℝ) (k : Signs) (s τ : ℝ) (p : Plane) : Pt :=
  arm D η k s τ (labelAt L p) p

def movie (D : Family L) (η : ℝ) (k : Signs) : Movie :=
  fun t => joined D η k (height L t) (roundTime t)

variable (D : Family L)

@[simp] theorem arm_zero (η : ℝ) (k : Signs) (s τ : ℝ) :
    arm D η k s τ 0 = axial D s τ := Fin.cases_zero

@[simp] theorem arm_succ (η : ℝ) (k : Signs) (s τ : ℝ) (i : Fin 3) :
    arm D η k s τ i.succ = finger L η (k i) i s ∘ locate L i := Fin.cases_succ i

theorem joined_wall (η : ℝ) (k : Signs) (s τ : ℝ) (hp : labelAt L p = 0) :
    joined D η k s τ p = axial D s τ p := by rw [joined,hp,arm_zero]

theorem joined_finger (η : ℝ) (k : Signs) (s τ : ℝ) (hp : labelAt L p = i.succ) :
    joined D η k s τ p = finger L η (k i) i s (locate L i p) := by
  rw [joined,hp,arm_succ]; rfl

theorem joined_site (η : ℝ) (k : Signs) (s τ : ℝ) (i : Fin 3) (hp : ‖p‖ < rim L) :
    joined D η k s τ (site L i p) = finger L η (k i) i s p := by
  have htag : labelAt L (site L i p) = i.succ :=
    (label_finger D.positive).mpr (by rwa [locate_site])
  rw [joined_finger D η k s τ htag,locate_site]

theorem joined_near (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (hp : ∀ i, 3*L/20 ≤ ‖locate L i p‖) :
    joined D η k s τ p = axial D s τ p := by
  cases e : labelAt L p using Fin.cases with
  | zero => exact joined_wall D η k s τ e
  | succ i =>
    have h := ((label_finger D.positive).mp e).le
    rw [joined_finger D η k s τ e, finger_collar D.positive he (hk i) i s h (hp i),
      site_locate, axial_fixed D hs (by linarith [D.positive,(site_bounds D.positive h).1])]

theorem tag_neighborhood (he : widthOK L η) (hk : Good k) (p : Plane) :
    ∀ᶠ q in 𝓝 p, ∀ s τ, Stage L s τ →
      joined D η k s τ q = arm D η k s τ (labelAt L p) q := by
  have hc (i : Fin 3) : ContinuousAt (fun q => ‖locate L i q‖) p :=
    (locate_chart L i).smooth.continuous.norm.continuousAt
  cases e : labelAt L p using Fin.cases with
  | zero =>
    have hn : ∀ᶠ q in 𝓝 p, ∀ i, 3*L/20 < ‖locate L i q‖ := by
      apply eventually_all.mpr
      intro i
      have h : 3*L/20 < ‖locate L i p‖ := by
        have h1 := (label_wall L p).mp e i
        unfold rim at h1
        linarith [D.positive]
      exact (hc i).eventually (lt_mem_nhds h)
    filter_upwards [hn] with q hq s τ h
    rw [arm_zero, joined_near D he hk h (fun i => (hq i).le)]
  | succ i =>
    have h := (label_finger D.positive).mp e
    have hn : ∀ᶠ q in 𝓝 p, ‖locate L i q‖ < rim L := (hc i).eventually (gt_mem_nhds h)
    filter_upwards [hn] with q hq s τ _
    rw [joined, (label_finger D.positive).mpr hq]

theorem arm_smooth (he : widthOK L η) (hk : Good k) (t : ℝ) (p : Plane) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane =>
      arm D η k (height L z.1) (roundTime z.1) (labelAt L p) z.2) (t,p) := by
  cases e : labelAt L p using Fin.cases with
  | zero =>
    simp only [arm_zero]
    exact (axial_smooth D).contDiffAt
  | succ i =>
    have hp := (label_finger D.positive).mp e
    have h : ContDiff ℝ ∞ (fun z : ℝ × Plane => (height L z.1,locate L i z.2)) :=
      ((height_smooth L).comp contDiff_fst).prodMk ((locate_chart L i).smooth.comp contDiff_snd)
    have hf := (finger_smooth (p:=locate L i p) D.positive he (hk i) i (height L t) hp.le).comp
      (f:=fun z : ℝ × Plane => (height L z.1, locate L i z.2)) (t,p) (h.contDiffAt (x:=(t,p)))
    simp only [arm_succ]
    exact hf

theorem smooth (he : widthOK L η) (hk : Good k) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => movie D η k z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,p⟩
  apply (arm_smooth D he hk t p).congr_of_eventuallyEq
  have h : Tendsto (Prod.snd : ℝ × Plane → Plane) (𝓝 (t,p)) (𝓝 p) := continuous_snd.continuousAt
  filter_upwards [h.eventually (tag_neighborhood D he hk p)] with z hz
  exact hz _ _ (clock D.positive z.1)

theorem arm_rank (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (p : Plane) :
    Function.Injective (fderiv ℝ (arm D η k s τ (labelAt L p)) p) := by
  cases e : labelAt L p using Fin.cases with
  | zero => rw [arm_zero]; exact (axial_chart D hs).rank p
  | succ i =>
    have hp := ((label_finger D.positive).mp e).le
    rw [arm_succ]
    exact rank_comp (locate_chart L i).smooth.contDiffAt
      (finger_slice D.positive he (hk i) i s hp)
      ((locate_chart L i).rank p) (finger_rank D.positive he (hk i) i s hp)

theorem joined_rank (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) (p : Plane) :
    Function.Injective (fderiv ℝ (joined D η k s τ) p) := by
  have h : joined D η k s τ =ᶠ[𝓝 p] arm D η k s τ (labelAt L p) :=
    (tag_neighborhood D he hk p).mono (fun _ h => h _ _ hs)
  rw [h.fderiv_eq]
  exact arm_rank D he hk hs p

theorem rank (he : widthOK L η) (hk : Good k) (t : ℝ) (p : Plane) :
    Function.Injective (fderiv ℝ (movie D η k t) p) :=
  joined_rank D he hk (clock D.positive t) p

theorem same_label (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (h : labelAt L p = labelAt L q) (hx : joined D η k s τ p = joined D η k s τ q) :
    p = q := by
  cases e : labelAt L p using Fin.cases with
  | zero =>
    rw [joined_wall D η k s τ e,joined_wall D η k s τ (h.symm.trans e)] at hx
    exact (axial_chart D hs).inj hx
  | succ i =>
    have f := h.symm.trans e
    rw [joined_finger D η k s τ e,joined_finger D η k s τ f] at hx
    have hp := (label_finger D.positive).mp e
    have hq := (label_finger D.positive).mp f
    exact (locate_chart L i).inj (finger_injective D.positive he (hk i) i s
      (mem_closedBall_zero_iff.mpr hp.le) (mem_closedBall_zero_iff.mpr hq.le) hx)

theorem no_four (he : widthOK L η) (hk : Good k) (hs : Stage L s τ)
    (pts : Fin 4 → Plane) (hd : Function.Injective pts) (X : Pt) :
    ¬ ∀ j, joined D η k s τ (pts j) = X := by
  intro hx
  have hl : Function.Injective (labelAt L ∘ pts) :=
    fun i j h => hd (same_label D he hk hs h ((hx i).trans (hx j).symm))
  have ho := Finite.surjective_of_injective hl
  apply disjoint_four D D.positive he hk hs X
  · obtain ⟨j,hj⟩ := ho 0
    exact ⟨pts j,(joined_wall D η k s τ hj).symm.trans (hx j)⟩
  intro i
  obtain ⟨j,hj⟩ := ho i.succ
  exact ⟨_,((label_finger D.positive).mp hj).le,
    (joined_finger D η k s τ hj).symm.trans (hx j)⟩

theorem avoids (he : widthOK L η) (hk : Good k) (t : ℝ)
    (pts : Fin 4 → Plane) (hd : Function.Injective pts) (X : Pt) :
    ¬ ∀ j, movie D η k t (pts j) = X :=
  no_four D he hk (clock D.positive t) pts hd X

theorem marked (he : widthOK L η) (hk : Good k) (hs : Stage L s τ) :
    joined D η k s τ 0 = origin s ∧ ∀ v, fderiv ℝ (joined D η k s τ) 0 v = wall v := by
  have h : joined D η k s τ =ᶠ[𝓝 0] arm D η k s τ (labelAt L 0) :=
    (tag_neighborhood D he hk 0).mono (fun _ h => h _ _ hs)
  rw [tag_zero D.positive (by rw [norm_zero]; linarith [D.positive]), arm_zero] at h
  rw [h.self_of_nhds,h.fderiv_eq]
  exact axial_marked D hs

end WallSwitch
end
