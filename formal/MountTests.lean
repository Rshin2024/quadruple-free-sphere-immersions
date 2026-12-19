import MountRemoval

/-!
# The one- and ten-event tests on a connected source

All five feet lie on a single chosen wall of the original sphere. The
four-test uses the first four and leaves the fifth disk flat. Every
event in these movies is an equality of four distinct actual preimages
in the source sphere, and every such equality is accounted for.
-/

noncomputable section
namespace Mount
open Set Filter Topology
open TestSpheres (Pt Param z radiusSq residual quadruple fourDistinct labels Ready Scale
  eventTime crossing crossingPt fourPath loop)
open SphereQ (S Map U)
open scoped ContDiff

variable {q : Param} {r : ℝ}

theorem first_four (h : Ready q) (X : Pt) :
    fourEvent q (radii 0 4 q) (weights 0 4) X ↔ quadruple (labels 4) q X := by
  rw [(ready_stage h 0 4).event]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,hi⟩ := TestSpheres.complement_four ha
    have he : i = 4 := by
      by_contra hn
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hn)
      obtain ⟨l,hl⟩ := hi k
      rw [hk] at hl
      have hw := (hx l).1.2
      rw [hl] at hw
      exact (by decide : ¬(4 : Fin 5).val < 4) hw
    subst i
    intro j
    obtain ⟨l,hl⟩ := hi j
    rw [labels,Function.comp_apply,← hl]
    exact (hx l).2
  · intro hx
    exact ⟨(4 : Fin 5).succAbove,Fin.succAbove_right_injective,fun k =>
      ⟨by fin_cases k <;> decide,hx k⟩⟩

theorem all_five (h : Ready q) (X : Pt) :
    fourEvent q (radii 0 5 q) (weights 0 5) X ↔ ∃ i, quadruple (labels i) q X := by
  rw [(ready_stage h 0 5).event]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,hi⟩ := TestSpheres.complement_four ha
    refine ⟨i,fun j => ?_⟩
    obtain ⟨l,hl⟩ := hi j
    rw [labels,Function.comp_apply,← hl]
    exact (hx l).2
  · rintro ⟨i,hx⟩
    exact ⟨i.succAbove,Fin.succAbove_right_injective,fun k =>
      ⟨⟨Nat.zero_le _,(i.succAbove k).isLt⟩,hx k⟩⟩

namespace Window
variable {f : Map} {x : S} {u : U} (W : Window f x u)

def four (r : ℝ) := W.run 0 4 (fourPath r)
def five (r : ℝ) := W.run 0 5 (loop r)

theorem four_regular (hf : SphereQ.Imm f) (h : Scale r) (b : Signs) :
    SphereQ.Regular (W.four r b) :=
  W.regular_run hf (TestSpheres.four_smooth r) (fun t => ready_stage (h.four_ready t) 0 4) b

theorem five_regular (hf : SphereQ.Imm f) (h : Scale r) (b : Signs) :
    SphereQ.Regular (W.five r b) :=
  W.regular_run hf (TestSpheres.loop_smooth r) (fun t => ready_stage (h.loop_ready t) 0 5) b

theorem four_inside (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) (t : ℝ) (y : S) :
    W.four r b t y ∈ u := W.slice_inside hf (ready_stage (h.four_ready t) 0 4) b y

theorem five_inside (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) (t : ℝ) (y : S) :
    W.five r b t y ∈ u := W.slice_inside hf (ready_stage (h.loop_ready t) 0 5) b y

theorem four_singular (hf : SphereQ.Free f) (h : Scale r) (b : Signs) (t : ℝ) (Y : Pt) :
    fourDistinct (W.four r b t) Y ↔ t = 0 ∧ Y = W.world 0 := by
  have hp := h.four_ready t
  rw [four,run,slice,W.four_iff hf (ready_stage hp 0 4).config,first_four hp,
    TestSpheres.quadruple_iff (TestSpheres.labels_strict 4).injective]
  have h0 : (fourPath r t).1 = 0 ↔ t = 0 := by
    have hr := (TestSpheres.four_range h.pos t).2
    exact ⟨fun hz => by
      rcases lt_trichotomy t 0 with hl|hl|hl
      · linarith [hr.1.mpr hl]
      · exact hl
      · linarith [hr.2.mpr hl],fun he => by
        rw [he,TestSpheres.four_middle h.pos (by linarith [h.pos]) (by linarith [h.pos])]⟩
  have h1 : W.localPoint Y = 0 ↔ Y = W.world 0 :=
    ⟨fun he => by rw [← he,W.world_local],fun he => by rw [he,W.local_world]⟩
  rw [show (fourPath r t).2 = 0 from rfl,zero_smul,h1]
  simp [TestSpheres.disc,h0,and_comm]

theorem five_singular (hf : SphereQ.Free f) (h : Scale r) (b : Signs) (t : ℝ) (Y : Pt) :
    fourDistinct (W.five r b t) Y ↔
      ∃ i s, t = eventTime r s i ∧ Y = W.world (crossingPt r s i) := by
  have hp := h.loop_ready t
  rw [five,run,slice,W.four_iff hf (ready_stage hp 0 5).config,all_five hp]
  refine exists_congr fun i => ?_
  rw [TestSpheres.loop_quadruple h.pos h.small]
  exact exists_congr fun s => and_congr_right fun _ =>
    ⟨fun he => by rw [← he,W.world_local],fun he => by rw [he,W.local_world]⟩

theorem five_event (h : Scale r) (b : Signs) (s : Bool) (i : Fin 5) :
    W.five r b (eventTime r s i) = W.slice 0 5 (crossing r s i) b := by
  rw [five,run,TestSpheres.loop_crossing h.pos h.small]

theorem five_distinct (hf : SphereQ.Free f) (h : Scale r) (b : Signs) (s : Bool) (i : Fin 5)
    (Y : Pt) :
    fourDistinct (W.five r b (eventTime r s i)) Y ↔ Y = W.world (crossingPt r s i) := by
  rw [W.five_singular hf h b]
  constructor
  · rintro ⟨j,w,he,hx⟩
    have hi := TestSpheres.event_injective h.pos h.small
      (a₁ := (s,i)) (a₂ := (w,j)) he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact hx
  · exact fun he => ⟨i,s,rfl,he⟩

theorem five_times (hf : SphereQ.Free f) (h : Scale r) (b : Signs) :
    {t | ∃ Y, fourDistinct (W.five r b t) Y} =
      Set.range (fun a : Bool × Fin 5 => eventTime r a.1 a.2) := by
  ext t
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨i,s,he,_⟩ := (W.five_singular hf h b t Y).mp hY
    exact ⟨(s,i),he.symm⟩
  · rintro ⟨⟨s,i⟩,rfl⟩
    exact ⟨_,(W.five_distinct hf h b s i _).mpr rfl⟩

theorem five_count (hf : SphereQ.Free f) (h : Scale r) (b : Signs) :
    {t | ∃ Y, fourDistinct (W.five r b t) Y}.ncard = 10 := by
  rw [W.five_times hf h b,← TestSpheres.event_set h.pos h.small]
  exact TestSpheres.exactly_ten h.pos h.small

theorem four_start (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) {t : ℝ} (ht : t < 0) :
    SphereQ.Joined u (W.four r b t) f :=
  W.remove_all hf (by decide : 4 ≤ 5) (Nat.zero_le 4) (ready_stage (h.four_ready t) 0 4)
    rfl ((TestSpheres.four_range h.pos t).2.1.mpr ht) b

theorem five_start (hf : SphereQ.Good u f) (h : Scale r) (b : Signs) :
    SphereQ.Joined u (W.five r b 0) f := by
  have he : loop r 0 = (-200*r,0) := TestSpheres.loop_before h.pos le_rfl
  exact W.remove_all hf le_rfl (Nat.zero_le 5) (ready_stage (h.loop_ready 0) 0 5)
    (by rw [he]) (by rw [he]; dsimp; linarith [h.pos]) b

theorem five_closed (h : Scale r) (b : Signs) :
    W.five r b (805*r) = W.five r b 0 := by
  simp only [five,run,TestSpheres.loop_before h.pos (le_refl 0),
    TestSpheres.loop_after h.pos (le_refl (805*r))]

end Window
end Mount
