import TubeTransport

/-!
# Preparing the two ends for a common transport

An admissible assembly may be larger than the width guaranteed by the
chosen transport. Freeze its geometry, reduce radii and widths together,
then run the transport. The original two endpoints need not satisfy
the smallness bound for the path between them.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology Manifold
namespace SphereQ.Tubes


variable {F : Movie} {u : U} {L a l t : ℝ} {W W' : Width} {D : Data F u L}

theorem Ready.down (H : Ready D W) (h : ∀ i, W' i ∈ Ioc 0 (W i)) : Ready D W' := by
  constructor
  · intro i
    obtain ⟨hh,hm⟩ := H.fit i
    have hi := h i
    exact ⟨⟨hi.1,hi.2.trans hh.2⟩,hm.pos,hi.1,hi.2.trans hm.thin,hm.join,
      by linarith [hm.stem,hi.2],by linarith [hm.rim,hi.2]⟩
  · intro s hs i q hq v hv
    exact H.regular s hs i q hq v (hv.trans (by linarith [(h i).2]))
  · intro s A p hp hv
    exact H.route s p hp (fun x => (hv x).trans (by linarith [(h (p x).1.val.1).2]))

def Data.freeze (D : Data F u L) (ht : t ∈ Icc (0:ℝ) 1) :
    Data (fun _ => F t) u L where
  toLayout := D.toLayout
  foot i _ := D.foot i t
  foot_cont i := (D.foot_cont i).comp (f:=fun z : ℝ × P => (t,z.2))
    (continuous_const.prodMk continuous_snd)
  foot_sep _ _ := D.foot_sep t ht
  inverse s _ i p hp := by
    obtain ⟨β,hβ,h0,he⟩ := D.inverse t ht i p hp
    let y := D.foot i t p
    let φ : ℝ × P → ℝ × P := fun z => (t,z.2)
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.prodMk contDiff_snd
    refine ⟨β ∘ φ,hβ.comp (s,ctr y) (f:=φ) hφ.contDiffAt,h0,?_⟩
    exact (hφ.continuous.continuousAt (x:=(s,ctr y))).eventually he
  tube i _ := D.tube i t
  smooth i := (D.tube_smooth i t).comp contDiff_snd
  rank _ _ := D.rank t ht
  base _ _ := D.base t ht
  ambient _ := D.ambient t
  read_cont := (D.ambient t).inverse_smooth.continuous.comp continuous_snd
  port i _ := D.port i t
  axial _ _ := D.axial t ht
  euclidean _ _ := D.euclidean t ht
  straight _ _ := D.straight t ht
  old_clear _ _ := D.old_clear t ht
  end_clear _ _ := D.end_clear t ht
  inside _ _ := D.inside t ht
  reserved _ _ := D.reserved t ht
  compatible _ _ := D.compatible t ht

theorem Ready.freeze (H : Ready D W) (ht : t ∈ Icc (0:ℝ) 1) : Ready (D.freeze ht) W :=
  ⟨H.fit,fun _ _ => H.regular t ht, fun _ _ p hp hv => H.route ⟨t,ht⟩ p hp hv⟩

theorem static_allowed {f : Map} (hf : Good u f) : Allowed u (fun _ => f) :=
  ⟨hf.imm.1.comp contMDiff_snd,fun _ => hf⟩

theorem Safe.shrink (H : Safe D a W) (ht : t ∈ Icc (0:ℝ) 1) (hf : Good u (F t))
    (hl : l ∈ Ioc 0 L) (hw : ∀ i, W' i ∈ Ioc 0 (W i)) (h' : ∀ i, W' i ≤ l/1000000) :
    Joined u (D.walk t a W) (D.walk t l W') := by
  let B := D.freeze ht
  let c := fun s => MarkedProfile.mix s a l
  let w := fun s (i : J) => MarkedProfile.mix s (W i) (W' i)
  have hc : ContDiff ℝ ∞ c := by unfold c MarkedProfile.mix; fun_prop
  have hh (i : J) : ContDiff ℝ ∞ (fun s => w s i) := by unfold w MarkedProfile.mix; fun_prop
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Safe B (c s) (w s) := by
    have hs' := sub_nonneg.mpr hs.2
    have hW (i : J) : w s i ∈ Ioc 0 (W i) := by
      refine ⟨mix_pos hs (H.fit i).1.1 (hw i).1,?_⟩
      unfold w MarkedProfile.mix
      linarith only [mul_le_mul_of_nonneg_left (hw i).2 hs.1]
    refine ⟨(H.ready.freeze ht).down hW,⟨mix_pos hs H.size.1 hl.1,?_⟩,fun i => ?_⟩
    · unfold c MarkedProfile.mix
      linarith only [mul_le_mul_of_nonneg_left H.size.2 hs',mul_le_mul_of_nonneg_left hl.2 hs.1]
    · unfold w c MarkedProfile.mix
      linarith only [mul_le_mul_of_nonneg_left (H.thin i) hs',mul_le_mul_of_nonneg_left (h' i) hs.1]
  have hj := B.joined (static_allowed hf) hc hh h
  have h0 : w 0 = W := by funext i; simp [w,MarkedProfile.mix]
  have h1 : w 1 = W' := by funext i; simp [w,MarkedProfile.mix]
  rw [h0,h1,show c 0 = a by simp [c,MarkedProfile.mix],
    show c 1 = l by simp [c,MarkedProfile.mix]] at hj
  exact hj

/-- Both endpoint assemblies can first be changed to one smaller
size and width. The actual profiles and parameter maps are preserved
at the original endpoints. -/
theorem transport_prepared (D : Data F u L) (hf : Allowed u F) (hu : IsOpen u)
    {a₀ a₁ : ℝ} {W₀ W₁ : Width}
    (h0 : Safe (D.freeze (t:=0) ⟨le_rfl,zero_le_one⟩) a₀ W₀)
    (h1 : Safe (D.freeze (t:=1) ⟨zero_le_one,le_rfl⟩) a₁ W₁) :
    Joined u (D.walk 0 a₀ W₀) (D.walk 1 a₁ W₁) := by
  obtain ⟨r,hr,h⟩ := transport D hf hu
  let l := min a₀ a₁
  have hl : l ∈ Ioc (0:ℝ) L :=
    ⟨lt_min h0.size.1 h1.size.1,(min_le_left _ _).trans h0.size.2⟩
  obtain ⟨w,hw⟩ := small_exists hr hl
  let v := fun i => min (w i) (min (W₀ i) (W₁ i))
  have hp (i : J) : 0 < v i :=
    lt_min (hw.widths i).1 (lt_min (h0.fit i).1.1 (h1.fit i).1.1)
  have hq (i : J) : v i ≤ l/1000000 := (min_le_left _ _).trans (hw.thin i)
  have hv : Small L r l v :=
    ⟨hl,fun i => ⟨hp i,(min_le_left _ _).trans_lt (hw.widths i).2⟩,hq⟩
  have H₀ : Joined u (D.walk 0 a₀ W₀) (D.walk 0 l v) :=
    h0.shrink (t:=0) ⟨le_rfl,zero_le_one⟩ (hf.good 0) hl
      (fun i => ⟨hp i,(min_le_right _ _).trans (min_le_left _ _)⟩) hq
  have H₁ : Joined u (D.walk 1 a₁ W₁) (D.walk 1 l v) :=
    h1.shrink (t:=1) ⟨zero_le_one,le_rfl⟩ (hf.good 1) hl
      (fun i => ⟨hp i,(min_le_right _ _).trans (min_le_right _ _)⟩) hq
  exact H₀.trans ((h l v l v hv hv).trans H₁.symm)

end SphereQ.Tubes
end
#print axioms SphereQ.Tubes.transport_prepared
