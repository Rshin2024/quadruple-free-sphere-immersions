import AccessNearest
import AccessSides
import MountWindow

/-!
# Mounting a test family in the chamber of a missed point

A nearest single sheet supplies the wall. The straight normal segment
from the specified point ends at radius 5L, outside the protected
closed ball of radius 4L. This leaves a buffer around all changed values
of the mounted experiment, which are within radius 3L. The sign is
chosen once and works for all sufficiently small scales.
-/

noncomputable section
open Set Filter Function Metric
open WallSwitch (Ambient Wall origin distSq)
open TestSpheres (orientation)
open scoped Topology ContDiff
namespace SphereQ.Access

variable {f : Map} {u : U} {x : S} {a : Y} {C : Ambient} {L r d : ℝ}

def axisPoint (f : Map) (x : S) (s : ℝ) := f x + s • N f x

/-- Even the distant part of the normal segment cannot return to the
small coordinate ball. Closeness in the chart forces the point back
onto the locally straight part of the normal axis. -/
theorem escape_axis (H : Wall f x u C r) (hf : Imm f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L ∈ Ioo (0 : ℝ) δ, ∀ s, 4*L < |s| →
      (4*L)^2 < distSq 0 (C.toLocal (axisPoint f x s)) := by
  have hn := norm_pos_iff.mpr (N_ne hf x)
  have hc : Continuous (fun X => ‖C.toWorld X - f x‖) :=
    (C.smooth.continuous.sub continuous_const).norm
  have hv : ∀ᶠ X in 𝓝 (0 : Y), ‖C.toWorld X - f x‖ < r*‖N f x‖ :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by
      change ‖C.toWorld 0 - f x‖ < _
      rw [H.center,sub_self,norm_zero]
      exact mul_pos H.positive hn))
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨R/4,by positivity,?_⟩
  intro L hL s hs
  by_contra! hh
  let X := C.toLocal (axisPoint f x s)
  have hx : X ∈ ball (0 : Y) R :=
    mem_ball_zero_iff.mpr ((WallSwitch.norm_bound (by linarith [hL.1]) hh).trans_lt
      (by linarith [hL.2]))
  have hnear : ‖C.toWorld (C.toLocal (axisPoint f x s)) - f x‖ < r*‖N f x‖ := hr hx
  rw [C.right,axisPoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hnear
  have hsmall : |s| < r := lt_of_mul_lt_mul_right hnear hn.le
  have he : C.toWorld (origin s) = axisPoint f x s := (H.segment hsmall.le).1
  rw [← he,C.left] at hh
  have hs' : s^2 ≤ (4*L)^2 := by simpa [distSq,origin] using hh
  exact hs.not_ge (abs_le_of_sq_le_sq hs' (by linarith [hL.1]))

def entryPath (f : Map) (x : S) (d : ℝ) (e : Bool) (L t : ℝ) : Y :=
  axisPoint f x (orientation e * ((1-t)*|d| + t*(5*L)))

theorem entry_smooth (f : Map) (x : S) (d : ℝ) (e : Bool) (L : ℝ) :
    ContDiff ℝ ∞ (entryPath f x d e L) := by
  unfold entryPath axisPoint
  fun_prop

def entry (e : Bool) (L : ℝ) := origin (orientation e * 5 * L)

def outside (f : Map) (C : Ambient) (L : ℝ) : Set Y :=
  {Y | Y ∉ range f ∧ (4*L)^2 < distSq 0 (C.toLocal Y)}

structure Arrival (f : Map) (a : Y) (C : Ambient) (e : Bool) (L : ℝ) : Prop where
  segment : ∃ γ : ℝ → Y, ContDiff ℝ ∞ γ ∧ γ 0 = a ∧ γ 1 = C.toWorld (entry e L) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outside f C L) ∧ (∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ a)
  joined : JoinedIn (outside f C L) a (C.toWorld (entry e L))
  ball : ∀ X, distSq 0 (X - entry e L) ≤ (L/2)^2 →
    JoinedIn (outside f C L) a (C.toWorld X)

theorem arrival (H : Wall f x u C L) (hf : Imm f) (h : Nearest f a x)
    (ha : a = axisPoint f x d) (e : Bool) (he : orientation e * |d| = d)
    (hfar : 5*L < |d|)
    (hout : ∀ s, 4*L < |s| → (4*L)^2 < distSq 0 (C.toLocal (axisPoint f x s))) :
    Arrival f a C e L := by
  let γ := entryPath f x d e L
  have hL := H.positive
  have h₀ : γ 0 = a := by simp [γ,entryPath,he,ha]
  have h₁ : γ 1 = C.toWorld (entry e L) := by
    have hb : distSq 0 (entry e L) ≤ (20*L)^2 := by
      simp only [distSq,entry,origin,sub_zero,mul_pow,(Mount.orient e).sq]
      nlinarith [sq_nonneg L]
    rw [H.frame _ hb]
    have ht : WallSwitch.transverse (entry e L) = 0 := WallSwitch.transverse_wall (0 : P)
    rw [ht,WallSwitch.patch_zero]
    simp [γ,entryPath,axisPoint,N,entry,origin,mul_assoc]
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ outside f C L := by
    let s := (1-t)*|d| + t*(5*L)
    have hlo : 5*L ≤ s := by unfold s; nlinarith [ht.2]
    have hhi : s ≤ |d| := by unfold s; nlinarith [ht.1]
    have hn : 0 < s := by linarith
    have hdist : |orientation e * s - d| < |d| := by
      calc
        _ = |orientation e * (s - |d|)| := by rw [mul_sub,he]
        _ = abs (s - |d|) := (Mount.orient e).abs _
        _ < |d| := by rw [abs_of_nonpos (sub_nonpos.mpr hhi)]; linarith
    refine ⟨h.clear ha hdist hf, hout _ ?_⟩
    change 4*L < |orientation e * s|
    rw [(Mount.orient e).abs,abs_of_pos hn]
    linarith
  have hne (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : γ t ≠ a := by
    have hlt : (1-t)*|d| + t*(5*L) < |d| := by nlinarith [ht.1]
    intro hz
    change axisPoint f x (orientation e * ((1-t)*|d| + t*(5*L))) = a at hz
    rw [ha] at hz
    have he' : orientation e * ((1-t)*|d| + t*(5*L)) = d :=
      smul_left_injective ℝ (N_ne hf x) (add_left_cancel hz)
    have hn : orientation e ≠ 0 := by cases e <;> norm_num [orientation]
    exact hlt.ne (mul_left_cancel₀ hn (he'.trans he.symm))
  have hj : JoinedIn (outside f C L) a (C.toWorld (entry e L)) := by
    refine JoinedIn.ofLine (entry_smooth f x d e L).continuous.continuousOn h₀ h₁ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hmem t ht
  refine ⟨⟨γ,entry_smooth _ _ _ _ _,h₀,h₁,hmem,hne⟩,hj,?_⟩
  intro X hX
  have heq : entry e L = origin (orientation e * (5*L)) := by rw [entry,mul_assoc]
  apply hj.trans
  let line := fun t : ℝ => entry e L + t • (X - entry e L)
  have hc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  refine JoinedIn.ofLine (C.smooth.continuous.comp hc).continuousOn
    (by simp [line]) (by simp [line]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hball : distSq 0 (line t - entry e L) ≤ (L/2)^2 := by
    unfold line
    rw [add_sub_cancel_left,Mount.dist_smul]
    have hs : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    exact (mul_le_mul_of_nonneg_left hX (sq_nonneg t)).trans
      (mul_le_of_le_one_left (sq_nonneg _) hs)
  rw [heq] at hball
  obtain ⟨hfree,hbound,_⟩ := side_ball H (Mount.orient e) hball
  refine ⟨hfree.2,?_⟩
  change _ < distSq 0 (C.toLocal (C.toWorld (line t)))
  rwa [C.left]

/-- The mounting chart, handedness and source point are independent of
the small scale. The travel path misses the whole original image, even
when its initial point a is the puncture omitted from the target u. -/
theorem mounting_windows (hu : IsOpen u) (hf : Good u f) (hr : Pairs f) (ha : a ∉ range f) :
    ∃ (x : S) (C : Ambient) (e : Bool) (R : ℝ), 0 < R ∧
      (∀ y, f y = f x → y = x) ∧ Nearest f a x ∧
      ∀ L ∈ Ioo (0 : ℝ) R, ∃ W : Mount.Window f x u,
        W.C = C ∧ W.L = L ∧ W.side = e ∧ Arrival f a C e L := by
  obtain ⟨x,hx,huniq,d,hd,hline⟩ := nearest_wall hf.imm hr ha
  obtain ⟨C,r,hr,hW⟩ := WallSwitch.wall_exists hf.imm huniq (hu.mem_nhds (hf.inside x))
  obtain ⟨δ,hδ,hes⟩ := escape_axis (hW (r/2) ⟨half_pos hr,half_lt_self hr⟩) hf.imm
  obtain ⟨e,he⟩ : ∃ e : Bool, orientation e * |d| = d := by
    rcases lt_or_gt_of_ne hd with hn|hp
    · exact ⟨true,by simp [orientation,abs_of_neg hn]⟩
    · exact ⟨false,by simp [orientation,abs_of_pos hp]⟩
  let R := min r (min δ (|d|/5))
  have hR : 0 < R := lt_min hr (lt_min hδ (by positivity))
  refine ⟨x,C,e,R,hR,huniq,hx,?_⟩
  intro L hL
  obtain ⟨h₁,h₂,h₃⟩ := (show L < r ∧ L < δ ∧ L < |d|/5 by simpa [R] using hL.2)
  let H := hW L ⟨hL.1,h₁⟩
  exact ⟨⟨C,L,e,H⟩,rfl,rfl,rfl,arrival H hf.imm hx hline e he (by linarith)
    (hes _ ⟨hL.1,h₂⟩)⟩

end SphereQ.Access
end
#print axioms SphereQ.Access.mounting_windows
