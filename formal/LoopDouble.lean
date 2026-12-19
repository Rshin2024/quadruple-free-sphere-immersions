import LoopCount

/-! # Pasting stationary movies, retaining every crossing -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Loops


variable {F G : Movie} {f g h : Map} {m n : ℕ} {s : ℝ}

def double (F G : Movie) (s : ℝ) := if s ≤ 1/2 then F (3*s) else G (3*s-2)

theorem double_early (hf : Frozen F f g) (hg : Frozen G g h) (hs : s < 2/3) :
    double F G s = F (3*s) := by
  unfold double
  split
  · rfl
  rw [hf.2 _ (by linarith),hg.1 _ (by linarith)]

theorem double_late (hf : Frozen F f g) (hg : Frozen G g h) (hs : 1/3 < s) :
    double F G s = G (3*s-2) := by
  unfold double
  split
  · rw [hf.2 _ (by linarith),hg.1 _ (by linarith)]
  rfl

theorem double_regular (hf : Leg F f g m) (hg : Leg G g h n) : Regular (double F G) := by
  constructor
  · rintro ⟨t,x⟩
    rcases lt_or_ge t (2/3) with ht|ht
    · have hl := hf.reg.1.retime (φ:=fun t => 3*t) (contDiff_const.mul contDiff_id)
      apply (hl (t,x)).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually (gt_mem_nhds ht)]
        with z hz
      exact congrFun (double_early hf.frozen hg.frozen hz) _
    have hr := hg.reg.1.retime (φ:=fun t => 3*t-2)
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
    apply (hr (t,x)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).eventually
      (lt_mem_nhds (by linarith : 1/3 < t))] with z hz
    exact congrFun (double_late hf.frozen hg.frozen hz) _
  intro t;unfold double;split
  · exact hf.reg.2 _
  · exact hg.reg.2 _

theorem double_transverse (hf : Leg F f g m) (hg : Leg G g h n) :
    TransverseOn (double F G) 0 1 := by
  intro t ht
  rcases lt_or_ge t (2/3) with hh|hh
  · apply hf.shifted (M:=fun _ => ContinuousLinearMap.id ℝ Y) (d:=0)
      (by norm_num : (3:ℝ) ≠ 0) contDiff_const (fun _ => injective_id) ht.2
    filter_upwards [gt_mem_nhds hh] with s hs
    rw [double_early hf.frozen hg.frozen hs]
    funext x
    simp [act]
  apply hg.shifted (M:=fun _ => ContinuousLinearMap.id ℝ Y) (d:=-2)
    (by norm_num : (3:ℝ) ≠ 0) contDiff_const (fun _ => injective_id) ht.2
  filter_upwards [lt_mem_nhds (show 1/3 < t by linarith)] with s hs
  rw [double_late hf.frozen hg.frozen hs]
  rfl

theorem double_times (hf : Leg F f g m) (hg : Leg G g h n) :
    times (double F G) 0 1 =
      (fun s => s/3) '' times F 0 1 ∪ (fun s => (s+2)/3) '' times G 0 1 := by
  ext y
  constructor
  · intro hy
    have hne : ¬Free (double F G y) := hy.2
    rcases le_or_gt y (1/2) with hh|hh
    · rw [double_early hf.frozen hg.frozen (by linarith)] at hne
      exact Or.inl ⟨_,⟨Ioo_subset_Icc_self (hf.interior hne),hne⟩,by dsimp;ring⟩
    rw [double_late hf.frozen hg.frozen (by linarith)] at hne
    exact Or.inr ⟨_,⟨Ioo_subset_Icc_self (hg.interior hne),hne⟩,by dsimp;ring⟩
  rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · obtain ⟨h0,h1⟩ := hx.1
    refine ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,?_⟩
    change ¬ Free (double F G (x/3))
    rw [double_early hf.frozen hg.frozen (by linarith),show 3*(x/3) = x by ring]
    exact hx.2
  obtain ⟨h0,h1⟩ := hx.1
  refine ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,?_⟩
  change ¬ Free (double F G ((x+2)/3))
  rw [double_late hf.frozen hg.frozen (by linarith),show 3*((x+2)/3)-2=x by ring]
  exact hx.2

theorem Leg.double (hf : Leg F f g m) (hg : Leg G g h n) :
    Leg (Loops.double F G) f h (m+n) := by
  refine ⟨double_regular hf hg,⟨?_,?_⟩,hf.begin_free,hg.end_free,double_transverse hf hg,?_⟩
  · intro t ht
    rw [double_early hf.frozen hg.frozen (by linarith),hf.frozen.1 _ (by linarith)]
  · intro t ht
    rw [double_late hf.frozen hg.frozen (by linarith),hg.frozen.2 _ (by linarith)]
  rw [double_times hf hg]
  have hi : Injective (fun s : ℝ => s/3) := by intro x y h;dsimp at h;linarith
  have hj : Injective (fun s : ℝ => (s+2)/3) := by intro x y h;dsimp at h;linarith
  rw [Set.ncard_union_eq _ ((hf.generic.finite hf.reg).image _) ((hg.generic.finite hg.reg).image _),
    Set.ncard_image_of_injective _ hi,Set.ncard_image_of_injective _ hj,hf.count,hg.count]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  dsimp at he
  linarith [hx.1.2,hy.1.1]

end SphereQ.Loops
end
