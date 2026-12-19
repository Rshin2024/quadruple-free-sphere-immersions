import RelativeReference
import Certificate

/-!
# Proper disks cut from the event ball

The fourth rim is the section at a prescribed signed height in
the orthogonal frame of the local comparison. Its source radius
changes with the height. The two poles on the fixed boundary sphere
stay off every such rim. The first three rims are the three fixed
coordinate circles.
-/

noncomputable section
open Set Function Filter Metric MarkedLabels MarkedDisks
open ChartMovie (signOK flatChart coordMap)
open scoped ContDiff Topology
namespace SphereQ.Relative

def sphereBall (R : ℝ) := {x : Pt | normSq x < R^2}

def toSpace : Pt →L[ℝ] MarkedBendBridge.E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => MarkedRound.vector x.1 x.2.1 x.2.2
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro c x; ext i; fin_cases i <;> rfl }

theorem coord_space (x : Pt) : coordMap (toSpace x) = x := rfl

theorem space_sq (x : Pt) : normSq x = ‖toSpace x‖^2 := FourDisk.sq_formula (toSpace x)

variable {R u : ℝ} {a : Fin 3 → ℝ}

theorem sphere_room (hR : 0 < R) : Room (sphereBall R) := by
  have h : sphereBall R = toSpace ⁻¹' ball 0 R := by
    ext x
    rw [sphereBall,mem_ofPred_eq,space_sq,mem_preimage,mem_ball_zero_iff,
      sq_lt_sq₀ (norm_nonneg _) hR.le]
  rw [h]
  exact ⟨isOpen_ball.preimage toSpace.continuous,
    (convex_ball _ _).linear_preimage toSpace.toLinearMap⟩

def footprint (R u : ℝ) := {q : Plane | u^2 + ‖q‖^2 < R^2}
def closedFootprint (R u : ℝ) := {q : Plane | u^2 + ‖q‖^2 ≤ R^2}

theorem footprint_center (h : |u| < R) : (0:Plane) ∈ footprint R u := by
  simp [footprint,sq_lt_sq,h,abs_of_pos (lt_of_le_of_lt (abs_nonneg _) h)]

theorem footprint_ball (R u : ℝ) : footprint R u = ball 0 (Real.sqrt (R^2-u^2)) := by
  ext p
  rw [footprint,mem_ofPred_eq,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _)]
  exact lt_sub_iff_add_lt'.symm

def domain (R : ℝ) (h : ℝ → ℝ) : Set Params := {z | z.1 ∈ footprint R (h z.2)}
def closedDomain (R : ℝ) (h : ℝ → ℝ) : Set Params :=
  {z | z.2 ∈ time ∧ z.1 ∈ closedFootprint R (h z.2)}

def disks (R : ℝ) : Domains := fun _ => domain R (fun _ => 0)
def closedDisks (R : ℝ) : Domains := fun _ => closedDomain R (fun _ => 0)

structure Height (R : ℝ) (h : ℝ → ℝ) : Prop where
  continuous : Continuous h
  bound : ∀ t ∈ time, |h t| < R

variable {h : ℝ → ℝ}

theorem Height.pos (hh : Height R h) : 0 < R :=
  (abs_nonneg _).trans_lt (hh.bound 0 ⟨le_rfl,zero_le_one⟩)

theorem flat_height (hR : 0 < R) : Height R (fun _ => 0) :=
  ⟨continuous_const,fun _ _ => by simpa using hR⟩

theorem Height.opened (hh : Height R h) : IsOpen (domain R h) :=
  isOpen_lt (((hh.continuous.comp continuous_snd).pow 2).add (continuous_fst.norm.pow 2))
    continuous_const

theorem Height.compact (hh : Height R h) : IsCompact (closedDomain R h) := by
  have hc : IsClosed (closedDomain R h) :=
    (isClosed_Icc.preimage continuous_snd).inter (isClosed_le
      (((hh.continuous.comp continuous_snd).pow 2).add (continuous_fst.norm.pow 2)) continuous_const)
  refine ((isCompact_closedBall (0:Plane) R).prod (show IsCompact time from isCompact_Icc))
    |>.of_isClosed_subset hc ?_
  intro z hz
  have he : h z.2 ^ 2 + ‖z.1‖ ^ 2 ≤ R^2 := hz.2
  exact ⟨mem_closedBall_zero_iff.mpr
    (le_of_sq_le_sq (by linarith [sq_nonneg (h z.2)]) hh.pos.le),hz.1⟩

theorem edge {z : Params} : z ∈ closedDomain R h \ domain R h ↔
    z.2 ∈ time ∧ h z.2 ^ 2 + ‖z.1‖^2 = R^2 := by
  change (_ ∧ h z.2 ^ 2 + ‖z.1‖^2 ≤ R^2) ∧ ¬ h z.2 ^ 2 + ‖z.1‖^2 < R^2 ↔ _
  exact ⟨fun hz => ⟨hz.1.1,le_antisymm hz.1.2 (not_lt.mp hz.2)⟩,
    fun hz => ⟨⟨hz.1,hz.2.le⟩,hz.2.not_lt⟩⟩

theorem disc_slice (R : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    region (domain R h) t = footprint R (h t) := rfl

theorem closed_slice (R : ℝ) (h : ℝ → ℝ) {t : ℝ} (ht : t ∈ time) :
    region (closedDomain R h) t = closedFootprint R (h t) := by
  ext p
  exact ⟨fun h' => h'.2,fun h' => ⟨ht,h'⟩⟩

theorem Height.film (hh : Height R h) {G : Params → Pt}
    (hs : ContDiffOn ℝ ∞ G (domain R h)) (hc : ContinuousOn G (closedDomain R h))
    (hi : ∀ z ∈ domain R h, z.2 ∈ time → G z ∈ sphereBall R)
    (he : ∀ z ∈ closedDomain R h \ domain R h, normSq (G z) = R^2) :
    Film (sphereBall R) (domain R h) (closedDomain R h) G := by
  refine ⟨hh.opened,hh.compact,hs,hc,fun z hz ht => ⟨ht,
    (show h z.2 ^ 2 + ‖z.1‖^2 < R^2 from hz).le⟩,hi,?_⟩
  intro z hz _ hx
  by_contra hn
  exact (he z ⟨hz,hn⟩).not_lt hx

def frameMap (a : Fin 3 → ℝ) : TestPoint →L[ℝ] Pt :=
  coordMap.comp (((ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (MarkedFrame.ν a 0)) +
    (MarkedFrame.straight a 0).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Plane ℝ))

def flat (a : Fin 3 → ℝ) (u : ℝ) (p : Plane) := frameMap a (p,u)
def axis (a : Fin 3 → ℝ) : Pt := frameMap a (0,1)

theorem frame_injective (ha : signOK a) : Injective (frameMap a) :=
  FourDisk.coords_injective.comp (ChartMovie.flatChart_injective ha)

theorem flat_sq (ha : signOK a) (p : Plane) (u : ℝ) :
    normSq (flat a u p) = u^2 + ‖p‖^2 :=
  (FourDisk.sq_formula _).trans (ChartMovie.flat_norm ha p u)

theorem flat_smooth (a : Fin 3 → ℝ) (u : ℝ) : ContDiff ℝ ∞ (flat a u) :=
  (frameMap a).contDiff.comp (contDiff_id.prodMk contDiff_const)

theorem flat_offset (a : Fin 3 → ℝ) (u t : ℝ) (q : Plane) :
    offset (flat a u) q (axis a) t = flat a (u+t) q := by
  rw [offset,flat,axis,← map_smul,← map_add]
  simp [flat]

theorem flat_lift (a : Fin 3 → ℝ) (u : ℝ) (z : TestPoint) :
    lift (flat a u) (axis a) z = frameMap a (0,u) + frameMap a z := by
  rw [lift,flat_offset,← map_add,flat]
  congr 1
  ext <;> simp

theorem flat_transverse (ha : signOK a) (u : ℝ) (p : Plane) :
    pairing (normal4 (flat a u) p) (axis a) ≠ 0 := by
  rw [← lift_jac (((flat_smooth _ _).differentiable (by simp)) p),jac_ne_iff,
    funext (flat_lift _ _),fderiv_const_add,(frameMap a).fderiv]
  exact frame_injective ha

theorem flat_chord (ha : signOK a) (hu : |u| < R) :
    Chord (sphereBall R) (footprint R u) (closedFootprint R u) (flat a u)
      0 (axis a) (-R-u) (R-u) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  have hR := (abs_nonneg _).trans_lt hu
  have hs : Sheet (sphereBall R) (footprint R u) (closedFootprint R u) (flat a u) := by
    have hh : Height R (fun _ => u) := ⟨continuous_const,fun _ _ => hu⟩
    have hft := hh.film (G := fun z => flat a u z.1)
      ((flat_smooth a u).comp contDiff_fst).contDiffOn
      ((flat_smooth a u).comp contDiff_fst).continuous.continuousOn
      (fun z hz _ => by rw [sphereBall,mem_ofPred_eq,flat_sq ha]; exact hz)
      (fun z hz => by rw [flat_sq ha]; exact (edge.mp hz).2)
    have ht : (0:ℝ) ∈ time := ⟨le_rfl,zero_le_one⟩
    have he := hft.at_time ht
    rw [disc_slice,closed_slice _ _ ht] at he
    exact he
  refine ⟨hs,footprint_center hu,flat_transverse ha _ _,by linarith,by linarith,?_,?_⟩
  · intro t ht
    rw [flat_offset,sphereBall,mem_ofPred_eq,flat_sq ha]
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      sq_lt_sq,abs_of_pos hR,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro q _ t he
  rw [flat_offset] at he
  obtain ⟨hq,ht⟩ := Prod.mk.inj (show (q,u) = (0,u+t) from frame_injective ha he)
  exact ⟨hq,by linarith⟩

end SphereQ.Relative
end
