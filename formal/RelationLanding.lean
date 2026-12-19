import RelationNearest

/-!
# Shrinking the two chart balls without losing access
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Metric Mount
open WallSwitch (distSq Wall patch branch coords Ambient origin)
open SphereQ.Access (outside entry axisPoint)
open TestSpheres (orientation)

variable {f : Map} {x : S} {u : U} {a : Y} {L : ℝ} {C : Ambient}
  {W : Window f x u}

theorem landing_size {Z : Y} (hz : distSq 0 (Z - entry W.side W.L) ≤ (W.L/2)^2) :
    W.C.toWorld Z ∈ outside f W.C W.L ∩ zone W := by
  have hh := W.pos
  have hd := WallSwitch.norm_bound (half_pos hh) hz
  have hu := norm_add_le (Z-entry W.side W.L) (entry W.side W.L)
  rw [sub_add_cancel,entry,mul_assoc,Access.origin_norm,(Mount.orient _).abs,
    abs_of_pos (show 0 < 5*W.L by linarith)] at hu
  rw [entry,mul_assoc] at hd
  have hs : ‖Z‖ ≤ 10*W.L := by linarith
  rw [entry,mul_assoc] at hz
  obtain ⟨ha,hb,_⟩ := Access.side_ball W.wall (Mount.orient _) hz
  refine ⟨⟨ha.2,?_⟩,?_⟩
  · rw [W.C.left]; exact hb
  change distSq 0 (W.C.toLocal (W.C.toWorld Z)) ≤ _
  rw [W.C.left]
  exact Access.cube_bound hs

theorem landing {Z : Y} (hz : distSq 0 (Z - entry W.side W.L) ≤ (W.L/2)^2) :
    JoinedIn (outside f W.C W.L ∩ zone W) (W.C.toWorld (entry W.side W.L)) (W.C.toWorld Z) := by
  let line := fun t : ℝ => entry W.side W.L + t • (Z - entry W.side W.L)
  have hc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  refine JoinedIn.ofLine (W.C.smooth.continuous.comp hc).continuousOn
    (by simp [line]) (by simp [line]) ?_
  rintro _ ⟨t,ht,rfl⟩
  apply landing_size
  change distSq 0 (line t - entry W.side W.L) ≤ _
  unfold line
  rw [add_sub_cancel_left,Mount.dist_smul]
  have hs : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  exact (mul_le_mul_of_nonneg_left hz (sq_nonneg t)).trans (mul_le_of_le_one_left (sq_nonneg _) hs)

namespace Track
variable (T : Track f a x)

theorem entry_eq (h : Wall f x u C L) : T.normal (5*L) = C.toWorld (entry T.side L) := by
  have hb : distSq 0 (entry T.side L) ≤ (20*L)^2 := by
    simp only [distSq,entry,origin,sub_zero,mul_pow,(Mount.orient _).sq]
    nlinarith [sq_nonneg L]
  rw [h.frame _ hb]
  have ht : WallSwitch.transverse (entry T.side L) = 0 := WallSwitch.transverse_wall (0:P)
  rw [ht,WallSwitch.patch_zero]
  simp [normal,Access.N,entry,origin,mul_assoc]

theorem approach (hf : Imm f) (h : Wall f x u C L)
    (hd : 5*L < T.d) (hout : ∀ s : ℝ, 4*L < |s| →
      (4*L)^2 < distSq 0 (C.toLocal (axisPoint f x s))) :
    JoinedIn (outside f C L ∩ T.route) T.p (C.toWorld (entry T.side L)) := by
  let g := fun t : ℝ => (1-t)*T.d + t*(5*L)
  have hc : Continuous g := by unfold g; fun_prop
  refine JoinedIn.ofLine (T.normal_continuous.comp hc).continuousOn
    (by simp [g,normal,T.axis]) (by simp [g,T.entry_eq h]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hl : 5*L ≤ g t := by unfold g; nlinarith [ht.2]
  have hu : g t ≤ T.d := by unfold g; nlinarith [ht.1]
  have hp : 0 < g t := by linarith [h.positive]
  refine ⟨⟨T.normal_clear hf ⟨hp,hu⟩,hout _ ?_⟩,.inr ⟨g t,⟨hp.le,hu⟩,rfl⟩⟩
  rw [(Mount.orient T.side).abs,abs_of_pos hp]
  linarith [h.positive]

theorem shrink (hu : IsOpen u) (hf : Good u f) (hg : Access.Pairs f)
    {V : Set Y} (hv : IsOpen V) (hx : f x ∈ V) :
    ∃ W : Window f x u, zone W ⊆ V ∧ ∀ Z, distSq 0 (Z - entry W.side W.L) ≤ (W.L/2)^2 →
      JoinedIn (outside f W.C W.L ∩ (T.route ∪ V)) a (W.C.toWorld Z) := by
  have huniq := T.near.unique hf.imm hg T.path.target_mem
  obtain ⟨C,R,hR,hw⟩ := WallSwitch.wall_exists hf.imm huniq (hu.mem_nhds (hf.inside x))
  have h0 := hw (R/2) ⟨half_pos hR,half_lt_self hR⟩
  obtain ⟨δ,hδ,hout⟩ := Access.escape_axis h0 hf.imm
  have hopen := hv.inter T.path_compact.isClosed.isOpen_compl
  have hmem : C.toWorld 0 ∈ V ∩ T.pathSetᶜ :=
    h0.center.symm ▸ (show f x ∈ V ∩ T.pathSetᶜ from
      ⟨hx,fun he => T.path_avoids he ⟨x,rfl⟩⟩)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((C.smooth.continuous.tendsto 0).eventually (hopen.eventually_mem hmem))
  let L := min (min R δ) (min (T.d/5) (ε/20)) / 2
  have hp := T.pos
  have hL : 0 < L := by unfold L; positivity
  have hs : L < min (min R δ) (min (T.d/5) (ε/20)) :=
    half_lt_self (by positivity)
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (show (L < R ∧ L < δ) ∧ L < T.d/5 ∧ L < ε/20 by simpa using hs)
  let W : Window f x u := ⟨C,L,T.side,hw L ⟨hL,h1⟩⟩
  have hb : zone W ⊆ V ∩ T.pathSetᶜ := by
    intro Y hy
    have hh : distSq 0 (C.toLocal Y) ≤ (20*L)^2 := hy
    have hm : C.toLocal Y ∈ ball (0 : SphereQ.Y) ε :=
      mem_ball_zero_iff.mpr ((WallSwitch.norm_bound (by positivity) hh).trans_lt (by linarith))
    have hq : C.toWorld (C.toLocal Y) ∈ V ∩ T.pathSetᶜ := he hm
    rwa [C.right] at hq
  have hpath : T.pathSet ⊆ outside f W.C W.L ∩ (T.route ∪ V) := by
    intro Z hz
    have hn : Z ∉ zone W := fun hh => (hb hh).2 hz
    change ¬distSq 0 _ ≤ _ at hn
    exact ⟨⟨T.path_avoids hz,by nlinarith⟩,.inl (.inl hz)⟩
  have hm := T.approach hf.imm W.wall (by change 5*L < T.d; linarith) (hout L ⟨hL,h2⟩)
  refine ⟨W,hb.trans inter_subset_left,fun Z hz => (T.path_connected.mono hpath).trans ?_⟩
  apply (hm.mono (inter_subset_inter_right _ subset_union_left)).trans
  exact (landing (W := W) hz).mono fun _ hh => ⟨hh.1,.inr (hb hh.2).1⟩

end Track
end SphereQ.Insertion
