import RelativePaths

/-!
# A single transverse crossing

A short normal segment is traversed from its positive end to its
negative end. The two connectors stay in the complement and can be
chosen in their path components. The clock has speed -4 through the
center, giving the positive sign for a positively oriented normal.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

def offset (g : Plane → Pt) (p : Plane) (v : Pt) (r : ℝ) := g p + r • v

structure Bridge (B : Set Pt) (d : Set Plane) (g : Plane → Pt) (p : Plane)
    (v : Pt) (r : ℝ) : Prop where
  source : p ∈ d
  transverse : pairing (normal4 g p) v ≠ 0
  pos : 0 < r
  inside : ∀ t ∈ Icc (-r) r, offset g p v t ∈ B
  unique : ∀ q ∈ d, ∀ t ∈ Icc (-r) r, g q = offset g p v t → q = p ∧ t = 0

variable {B : Set Pt} {d k : Set Plane} {g : Plane → Pt}
  {p : Plane} {x a v : Pt} {r t : ℝ}

theorem Bridge.clear (h : Bridge B d g p v r) (ht : t ∈ Icc (-r) r) (hn : t ≠ 0) :
    offset g p v t ∈ air B d g := by
  refine ⟨h.inside _ ht,?_⟩
  rintro ⟨q,hq,he⟩
  exact hn (h.unique q hq t ht he).2

theorem Bridge.plus (h : Bridge B d g p v r) : offset g p v r ∈ air B d g :=
  h.clear ⟨neg_le_self h.pos.le,le_rfl⟩ h.pos.ne'

theorem Bridge.minus (h : Bridge B d g p v r) : offset g p v (-r) ∈ air B d g :=
  h.clear ⟨le_rfl,neg_le_self h.pos.le⟩ (neg_ne_zero.mpr h.pos.ne')

theorem Bridge.shrink (h : Bridge B d g p v r) (ht : t ∈ Ioc 0 r) : Bridge B d g p v t :=
  ⟨h.source,h.transverse,ht.1,fun u hu => h.inside u
    (Icc_subset_Icc (neg_le_neg ht.2) ht.2 hu),
    fun q hq u hu => h.unique q hq u (Icc_subset_Icc (neg_le_neg ht.2) ht.2 hu)⟩

theorem pairing_neg (u v : Pt) : pairing u (-v) = -pairing u v := by
  simp [pairing]
  ring

theorem pairing_smul (u v : Pt) (t : ℝ) : pairing u (t • v) = t * pairing u v := by
  simp [pairing]
  ring

theorem offset_neg (g : Plane → Pt) (p : Plane) (v : Pt) (s : ℝ) :
    offset g p (-v) s = offset g p v (-s) := by simp [offset]

theorem Bridge.reverse (h : Bridge B d g p v r) : Bridge B d g p (-v) r := by
  refine ⟨h.source,by rw [pairing_neg]; exact neg_ne_zero.mpr h.transverse,h.pos,?_,?_⟩
  · intro s hs
    rw [offset_neg]
    exact h.inside _ ⟨neg_le_neg hs.2,neg_le.mp hs.1⟩
  intro q hq s hs he
  rw [offset_neg] at he
  obtain ⟨hu,hv⟩ := h.unique q hq (-s) ⟨neg_le_neg hs.2,neg_le.mp hs.1⟩ he
  exact ⟨hu,neg_eq_zero.mp hv⟩

def sweep (s : ℝ) :=
  (1 - clip (8*s-2)) + (clip (8*s-2) - clip (8*s-5)) * (2 - 4*s) - clip (8*s-5)

theorem sweep_smooth : ContDiff ℝ ∞ sweep := by
  have h (x : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => clip (8*t-x)) :=
    clip_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub (h 2)).add (((h 2).sub (h 5)).mul
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub (h 5)

theorem sweep_left (ht : t ≤ 1/4) : sweep t = 1 := by
  simp [sweep,clip_zero (by linarith : 8*t-2 ≤ 0),clip_zero (by linarith : 8*t-5 ≤ 0)]

theorem sweep_right (ht : 3/4 ≤ t) : sweep t = -1 := by
  simp [sweep,clip_one (by linarith : 1 ≤ 8*t-2),clip_one (by linarith : 1 ≤ 8*t-5)]

theorem sweep_middle (ht : t ∈ Icc (3/8:ℝ) (5/8)) : sweep t = 2 - 4*t := by
  simp [sweep,clip_one (by linarith [ht.1] : 1 ≤ 8*t-2),
    clip_zero (by linarith [ht.2] : 8*t-5 ≤ 0)]

theorem sweep_mem (t : ℝ) : sweep t ∈ Icc (-1:ℝ) 1 ∧ (sweep t = 0 ↔ t = 1/2) := by
  rcases le_or_gt t (1/4) with h|h
  · rw [sweep_left h]
    exact ⟨by norm_num,iff_of_false one_ne_zero (by linarith)⟩
  rcases le_or_gt (3/4) t with h'|h'
  · rw [sweep_right h']
    exact ⟨by norm_num,iff_of_false (by norm_num) (by linarith)⟩
  rcases lt_trichotomy t (1/2) with h₁|h₁|h₁
  · have hc := clip_mem (8*t-2)
    unfold sweep
    rw [clip_zero (by linarith : 8*t-5 ≤ 0)]
    have hl : 0 < 1-clip (8*t-2)+(clip (8*t-2)-0)*(2-4*t)-0 := by
      nlinarith [hc.2,mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ 2-4*t by linarith)]
    exact ⟨⟨by linarith,by nlinarith [hc.1]⟩,iff_of_false hl.ne' h₁.ne⟩
  · rw [sweep_middle (by constructor <;> linarith),h₁]
    norm_num
  have hc := clip_mem (8*t-5)
  unfold sweep
  rw [clip_one (by linarith : 1 ≤ 8*t-2)]
  have hl : 1-(1:ℝ)+(1-clip (8*t-5))*(2-4*t)-clip (8*t-5) < 0 := by
    nlinarith [hc.1,hc.2]
  exact ⟨⟨by nlinarith [hc.2],by linarith⟩,iff_of_false hl.ne h₁.ne'⟩

def bridgePath (g : Plane → Pt) (p : Plane) (v : Pt) (r : ℝ) (c e : ℝ → Pt) (s : ℝ) :=
  offset g p v (sweep s * r) +
    (c (clip (4*s)) - offset g p v r) + (e (clip (4*s-3)) - offset g p v (-r))

variable {c e : ℝ → Pt}

theorem bridge_left (he : e 0 = offset g p v (-r)) (ht : t ≤ 1/4) :
    bridgePath g p v r c e t = c (clip (4*t)) := by
  simp [bridgePath,sweep_left ht,clip_zero (by linarith : 4*t-3 ≤ 0),he]

theorem bridge_right (hc : c 1 = offset g p v r) (ht : 3/4 ≤ t) :
    bridgePath g p v r c e t = e (clip (4*t-3)) := by
  simp [bridgePath,sweep_right ht,clip_one (by linarith : 1 ≤ 4*t),hc]

theorem bridge_middle (hc : c 1 = offset g p v r) (he : e 0 = offset g p v (-r))
    (ht : t ∈ Icc (1/4:ℝ) (3/4)) :
    bridgePath g p v r c e t = offset g p v (sweep t * r) := by
  simp [bridgePath,clip_one (by linarith [ht.1] : 1 ≤ 4*t),
    clip_zero (by linarith [ht.2] : 4*t-3 ≤ 0),hc,he]

theorem bridge_deriv (hc : c 1 = offset g p v r) (he : e 0 = offset g p v (-r)) :
    HasDerivAt (bridgePath g p v r c e) ((-(4*r)) • v) (1/2) := by
  have hl : HasDerivAt (fun t : ℝ => (2-4*t)*r) (-(4*r)) (1/2) := by
    apply (((hasDerivAt_id' (1/2:ℝ)).const_mul 4).const_sub 2 |>.mul_const r).congr_deriv
    ring
  apply ((hl.smul_const v).const_add (g p)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (3/8:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 5/8)] with t ht
  rw [bridge_middle hc he ⟨by linarith [ht.1],by linarith [ht.2]⟩,sweep_middle
    ⟨ht.1.le,ht.2.le⟩]
  rfl

theorem Bridge.path (h : Bridge B d g p v r)
    (hc : Route (air B d g) x (offset g p v r) c)
    (he : Route (air B d g) (offset g p v (-r)) a e) :
    Route B x a (bridgePath g p v r c e) ∧
    (∀ q ∈ d, ∀ s ∈ time, g q = bridgePath g p v r c e s ↔ q = p ∧ s = 1/2) := by
  have ht (s : ℝ) : sweep s * r ∈ Icc (-r) r := by
    obtain ⟨hl,hu⟩ := (sweep_mem s).1
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hl h.pos.le,
      by simpa using mul_le_mul_of_nonneg_right hu h.pos.le⟩
  have hs : ContDiff ℝ ∞ (bridgePath g p v r c e) := by
    have h₀ : ContDiff ℝ ∞ (fun s => offset g p v (sweep s * r)) :=
      contDiff_const.add ((sweep_smooth.mul contDiff_const).smul contDiff_const)
    have h₁ : ContDiff ℝ ∞ (fun s : ℝ => clip (4*s)) :=
      clip_smooth.comp (contDiff_const.mul contDiff_id)
    have h₂ : ContDiff ℝ ∞ (fun s : ℝ => clip (4*s-3)) :=
      clip_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (h₀.add ((hc.smooth.comp h₁).sub contDiff_const)).add
      ((he.smooth.comp h₂).sub contDiff_const)
  refine ⟨⟨hs,?_,?_,?_⟩,?_⟩
  · rw [bridge_left he.start (by norm_num : (0:ℝ) ≤ 1/4),
      clip_zero (by norm_num : (4:ℝ)*0 ≤ 0),hc.start]
  · rw [bridge_right hc.finish (by norm_num : (3/4:ℝ) ≤ 1),
      clip_one (by norm_num : (1:ℝ) ≤ 4*1-3),he.finish]
  · intro s _
    rcases le_or_gt s (1/4) with h₁|h₁
    · rw [bridge_left he.start h₁]
      exact (hc.inside (clip_mem _)).1
    rcases le_or_gt (3/4) s with h₂|h₂
    · rw [bridge_right hc.finish h₂]
      exact (he.inside (clip_mem _)).1
    rw [bridge_middle hc.finish he.start ⟨h₁.le,h₂.le⟩]
    exact h.inside _ (ht s)
  intro q hq s _
  constructor
  · intro hm
    rcases le_or_gt s (1/4) with h₁|h₁
    · rw [bridge_left he.start h₁] at hm
      exact ((hc.inside (clip_mem _)).2 ⟨q,hq,hm⟩).elim
    rcases le_or_gt (3/4) s with h₂|h₂
    · rw [bridge_right hc.finish h₂] at hm
      exact ((he.inside (clip_mem _)).2 ⟨q,hq,hm⟩).elim
    rw [bridge_middle hc.finish he.start ⟨h₁.le,h₂.le⟩] at hm
    obtain ⟨hp,hz⟩ := h.unique q hq _ (ht s) hm
    exact ⟨hp,(sweep_mem s).2.mp ((mul_eq_zero.mp hz).resolve_right h.pos.ne')⟩
  rintro ⟨rfl,rfl⟩
  rw [bridge_middle hc.finish he.start (by norm_num : (1/2:ℝ) ∈ Icc (1/4:ℝ) (3/4)),
    (sweep_mem _).2.mpr rfl]
  simp [offset]

theorem Bridge.walk (h : Bridge B d g p v r) (hg : Sheet B d k g) (hb : Room B)
    (hx : JoinedIn (air B d g) x (offset g p v r))
    (ha : JoinedIn (air B d g) a (offset g p v (-r))) :
    Walk B d g x a (sgn (pairing (normal4 g p) v)) := by
  obtain ⟨c,hc⟩ := runs_of_joined (hg.air_open hb) hx
  obtain ⟨e,he⟩ := runs_of_joined (hg.air_open hb) ha.symm
  obtain ⟨ht,hi⟩ := h.path hc he
  have hd := (hg.smooth.contDiffAt (hg.opened.mem_nhds h.source)).differentiableAt (by simp)
  have hj : jac eTest (test g (bridgePath g p v r c e)) (p,1/2) =
      4*r*pairing (normal4 g p) v := by
    rw [test_jac hd (bridge_deriv hc.finish he.start),pairing_smul,neg_mul,neg_neg]
  refine ⟨_,{(p,1/2)},ht,⟨?_,?_⟩,?_⟩
  · rintro ⟨q,s⟩
    rw [Finset.mem_singleton,Prod.mk.injEq,test,sub_eq_zero]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨h.source,by norm_num⟩,(hi _ h.source _ (by norm_num [time])).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨⟨hq,hs,h's⟩,hz⟩
      exact (hi q hq s ⟨hs.le,h's.le⟩).mp hz
  · intro z hz
    rw [Finset.mem_singleton.mp hz,hj]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h.pos.ne') h.transverse
  · rw [indexSum,Finset.sum_singleton,hj,sgn_mul_pos (mul_pos (by norm_num) h.pos)]

theorem sign_ne {z : ℝ} (hz : z ≠ 0) : sgn z ≠ 0 := by
  rcases hz.lt_or_gt with h|h
  · simp [sgn,h]
  · simp [sgn,h,h.not_gt]

theorem Bridge.separated (h : Bridge B d g p v r) (hg : Sheet B d k g) (hb : Room B) :
    ¬ JoinedIn (air B d g) (offset g p v r) (offset g p v (-r)) := by
  intro he
  exact sign_ne h.transverse (Walk.unique hg hb h.plus h.minus
    (h.walk hg hb (JoinedIn.refl h.plus) (JoinedIn.refl h.minus)) (Walk.free hg hb he))

end SphereQ.Relative
end
