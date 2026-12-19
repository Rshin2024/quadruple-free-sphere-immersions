import LayoutStretch

/-! # Recutting all four axes while fixing their ends -/
noncomputable section
open Set Filter Function Metric MarkedDisks
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open Tubes (J Section Width Data Layout Small Core)

variable {K : Kit} {u : U} {f : Map} {e d j : Width} {r L : ℝ}

def Shorter (d e : Width) := ∀ i, 0 < e i ∧ e i ≤ d i

def relabel (h : Shorter d e) (z : Stations e) : Stations d :=
  ⟨(z.val.1,speedup (d z.val.1) (e z.val.1) z.val.2),
    z.property.1.trans_le (speedup_ge (h _).2 _),
    speedup_le (h _).1 (h _).2 z.property.2⟩

theorem label_injective (h : Shorter d e) :
    Injective (fun z : J × ℝ => (z.1,speedup (d z.1) (e z.1) z.2)) := by
  rintro ⟨i,a⟩ ⟨k,b⟩ he
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  exact Prod.ext rfl ((speedup_mono (h i).1 (h i).2).injective hh)

theorem relabel_injective (h : Shorter d e) : Injective (relabel h) :=
  fun _ _ he => Subtype.ext (label_injective h (congrArg (fun c : Stations d => c.val) he))

def relabelCore (h : Shorter d e) (z : Core L e) : Core L d :=
  ⟨(z.val.1,speedup (d z.val.1) (e z.val.1) z.val.2),
    z.property.1.trans (speedup_ge (h _).2 _),speedup_le (h _).1 (h _).2 z.property.2⟩

theorem relabelCore_injective (h : Shorter d e) :
    Injective (relabelCore (L:=L) h) :=
  fun _ _ he => Subtype.ext (label_injective h (congrArg (fun c : Core L d => c.val) he))

theorem pull_rank {B : Section → Y} {d e : ℝ} {z : Section}
    (h : 0 < e) (he : e ≤ d) (hs : ContDiff ℝ ∞ B)
    (hi : Injective (fderiv ℝ B (lift d e z))) :
    Injective (fderiv ℝ (B ∘ lift d e) z) := by
  rw [fderiv_comp z (hs.differentiable (by simp) _)
    ((lift_smooth _ _).differentiable (by simp) _)]
  exact hi.comp (lift_rank h he z)

theorem Valid.recut (hk : Valid u f K) (h : Shorter K.stop e) :
    Valid u f (K.recut e) := by
  refine ⟨fun i => (h i).1,hk.rim_pos,hk.smooth_foot,hk.regular_foot,hk.disjoint,
    fun i => (hk.smooth i).comp (lift_smooth _ _),?_,?_,?_,hk.center,hk.clear,
    fun z => hk.away (relabel h z),fun z => hk.inside (relabel h z),
    hk.compatible.restrict injective_id (relabel_injective h)⟩
  · intro i q hq
    apply pull_rank (h i).1 (h i).2 (hk.smooth i)
    exact hk.rank i _ ⟨hq.1.trans (speedup_ge (h i).2 q),speedup_le (h i).1 (h i).2 hq.2⟩
  · intro i p hp
    change K.tube i (speedup (K.stop i) (e i) (e i),p) = _
    rw [speedup_end _ (h i).1]
    exact hk.base i p hp
  · obtain ⟨s,hs,hc⟩ := hk.straight
    have hh : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, r < e i / 3 :=
      eventually_all.mpr fun i => gt_mem_nhds (by linarith [(h i).1])
    have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    have ht : ∀ᶠ r in 𝓝 (0:ℝ), r < s := gt_mem_nhds hs
    obtain ⟨r,hr,h1,h2⟩ := (hp.and
      (eventually_nhdsWithin_of_eventually_nhds (hh.and ht))).exists
    refine ⟨r,hr,fun i => ?_⟩
    obtain ⟨T,hT,hS⟩ := hc i
    refine ⟨T,hT,?_⟩
    intro z hz hv
    have he : lift (K.stop i) (e i) z = z := Prod.ext
      (speedup_early _ (h i).1 (((le_abs_self _).trans hz).trans (h1 i).le)) rfl
    exact (congrArg (K.tube i) he).trans (hS _ (hz.trans h2.le) (hv.trans h2.le))

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.Valid.recut
