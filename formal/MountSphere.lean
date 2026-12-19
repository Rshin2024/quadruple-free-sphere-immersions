import MountWindow

/-!
# Exact fourfold loci on the connected source

The chart at the chosen singleton fibre contains every changed value.
At a fourfold preimage at least one source point must have changed.
This reduces every possible event, including events away from the
experiment, to the full-sphere polynomial calculation.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks
open WallSwitch (Chart vec wall distSq Wall Ambient)
open TestSpheres (Pt Param z orientation residual fourDistinct)
open SphereQ (S Map U)
open scoped ContDiff

def study (X : Pt) := Main X ∧ distSq 0 (box X) < 3000^2

variable {f : Map} {x y : S} {u : U} {R s : Values} {q : Param} {p : Plane} {X Y : Pt}
  {i : Fin 5} {b : Signs}

theorem box_bound (hu : q.1 ≤ 1) (hv : |q.2| ≤ 1/1000)
    (he : residual q X (z i) = 0) : distSq 0 (box X) < 3000^2 := by
  have hn : ¬(X.2.2 ≤ -300 ∨ 200 ≤ X.2.2 ∨ 140 ≤ |X.1| ∨ 160 ≤ |X.2.1|) :=
    fun h => (TestSpheres.outside_box hu hv h i).ne' he
  push Not at hn
  have hx := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 140)).mpr hn.2.2.1
  have hy := (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 160)).mpr hn.2.2.2
  rw [sq_abs] at hx hy
  have hz := (sq_lt_sq₀ (show 0 ≤ X.2.2 + 2000 by linarith [hn.1])
    (show (0:ℝ) ≤ 2200 by norm_num)).mpr (by linarith [hn.2.1])
  simp only [distSq,box,sub_zero]
  linarith

theorem Config.study_of_event (h : Config q R s) (he : fourEvent q R s X) : study X := by
  refine ⟨h.main_of_event he,?_⟩
  obtain ⟨_,_,hm⟩ := he
  exact box_bound h.u h.v (hm 0).2

namespace Window
variable (W : Window f x u)

theorem window_fibre (R s : Values) (b : Signs)
    (hy : distSq 0 (W.C.toLocal Y) ≤ (12*W.L)^2) (he : W.mounted R s b y = Y) :
    y = W.original (W.oldCode y) ∧
    assembly R s (polarities W.side b) (W.oldCode y) = box (W.localPoint Y) := by
  rw [mounted,WallSwitch.graft] at he
  split at he
  · rename_i h
    constructor
    · rw [original,oldCode,smul_inv_smul₀ W.scale_ne]
      exact (W.wall.exact (by nlinarith)).2
    · rw [localPoint,box_unbox,← he,W.C.left,board,W.decode_encode]
      rfl
  · rename_i h
    rw [← he] at hy
    unfold WallSwitch.coords at h
    exfalso
    exact h (by nlinarith [sq_pos_of_pos W.pos])

theorem world_bound (hx : distSq 0 (box X) ≤ 3000^2) :
    distSq 0 (W.C.toLocal (W.world X)) ≤ (3*W.L)^2 := by
  rw [world,W.C.left]
  exact W.encode_bound hx

theorem world_inside (hx : distSq 0 (box X) ≤ 3000^2) : W.world X ∈ u := by
  have h := W.world_bound hx
  have hu := W.wall.inside _ (show distSq 0 (W.C.toLocal (W.world X)) ≤ (20*W.L)^2 by nlinarith)
  rwa [W.C.right] at hu

def label (y : S) := tag (W.oldCode y)

theorem realize (h : Config q R s) (b : Signs) (hm : Main X) (he : meets q R s X i) :
    ∃ y, W.label y = some i ∧ W.mounted R s b y = W.world X := by
  obtain ⟨p,ht,hp,hx⟩ := h.realize hm (polarities W.side b) he
  exact ⟨W.original p,by rw [label,W.oldCode_original hp,ht],
    by rw [W.mounted_original _ _ _ hp,hx]; rfl⟩

theorem world_fibre (h : Config q R s) (b : Signs) (hx : study X)
    (he : W.mounted R s b y = W.world X) :
    y = W.original (W.oldCode y) ∧ ∃ i, W.label y = some i ∧ meets q R s X i := by
  obtain ⟨hy,hh⟩ := W.window_fibre R s b (by nlinarith [W.world_bound hx.2.le]) he
  rw [W.local_world] at hh
  exact ⟨hy,h.locate hx.1 hh⟩

theorem world_unique (h : Config q R s) (hx : study X) {v w : S}
    (hv : W.mounted R s b v = W.world X) (hw : W.mounted R s b w = W.world X)
    (he : W.label v = W.label w) : v = w := by
  have hb : distSq 0 (W.C.toLocal (W.world X)) ≤ (12*W.L)^2 := by
    nlinarith [W.world_bound hx.2.le]
  obtain ⟨h1,h2⟩ := W.window_fibre R s b hb hv
  obtain ⟨h3,h4⟩ := W.window_fibre R s b hb hw
  exact h1.trans ((congrArg W.original (h.valid.same_tag (h2.trans h4.symm) he)).trans h3.symm)

theorem world_meets (h : Config q R s) (b : Signs) (hx : study X) (i : Fin 5) :
    meets q R s X i ↔ ∃! y, W.label y = some i ∧ W.mounted R s b y = W.world X := by
  constructor
  · intro he
    obtain ⟨y,hy,hv⟩ := W.realize h b hx.1 he
    exact ⟨y,⟨hy,hv⟩,fun _ hw => W.world_unique h hx hw.2 hv (hw.1.trans hy.symm)⟩
  · rintro ⟨y,⟨hy,hv⟩,_⟩
    obtain ⟨j,hj,hh⟩ := (W.world_fibre h b hx hv).2
    exact (Option.some.inj (hj.symm.trans hy)) ▸ hh

theorem four_iff (hf : SphereQ.Free f) (h : Config q R s) (b : Signs) (Y : Pt) :
    fourDistinct (W.mounted R s b) Y ↔ fourEvent q R s (W.localPoint Y) := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hb : distSq 0 (W.C.toLocal Y) ≤ (12*W.L)^2 := by
      by_contra! hn
      apply hf Y a
      refine ⟨ha,fun j => ?_⟩
      by_cases hm : W.mounted R s b (a j) = f (a j)
      · exact hm.symm.trans (he j)
      have hk := (W.changed h.valid b hm).2
      rw [he] at hk
      nlinarith
    have hw (j : Fin 4) := W.window_fibre R s b hb (he j)
    apply (h.four_iff (polarities W.side b) _).mp
    refine ⟨fun j => W.oldCode (a j),?_,fun j => (hw j).2⟩
    intro j k hjk
    exact ha ((hw j).1.trans ((congrArg W.original hjk).trans (hw k).1.symm))
  · intro he
    have hm := h.main_of_event he
    obtain ⟨a,ha,hh⟩ := he
    choose v hv hx using fun k => W.realize h b hm (hh k)
    refine ⟨v,fun j k heq => ha (Option.some.inj ?_),fun k => (hx k).trans (W.world_local Y)⟩
    rw [← hv,← hv,heq]

theorem free (hf : SphereQ.Free f) (h : Config q R s) (b : Signs)
    (ho : ∀ X, ¬fourEvent q R s X) : SphereQ.Free (W.mounted R s b) := by
  rintro Y a ⟨ha,he⟩
  exact ho _ ((W.four_iff hf h b Y).mp ⟨a,ha,he⟩)

theorem negative (hf : SphereQ.Free f) (h : Config q R s) (b : Signs)
    (hv : q.2 = 0) (hu : q.1 < 0) : SphereQ.Free (W.mounted R s b) :=
  W.free hf h b (cubic_free hv hu)

end Window
end Mount
