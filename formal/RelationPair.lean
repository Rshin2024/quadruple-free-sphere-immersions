import RelationLanding

/-!
# Two disjoint four-tests commute

The two supporting walls may have unrelated chart orientations. An
independent choice of the actual sign pattern at each wall compensates
for this. The two final parametrized maps agree pointwise.
-/

noncomputable section
namespace SphereQ.Insertion
open Set Filter Topology Mount
open SphereQ.Access (outside entry)
open TestSpheres (Scale)

variable {a : Y} {D : Operations a} {w : S → Bool} {m n : ℕ}

theorem disjoint_windows (c : Pointed a) :
    ∃ (f : Map) (x y : S) (W : Window f x ({a}ᶜ)) (V : Window f y ({a}ᶜ)),
      At ({a}ᶜ) f c ∧ Disjoint (zone W) (zone V) ∧ SafeEntry W V a ∧ SafeEntry V W a := by
  have hu : IsOpen ({a}ᶜ : U) := isClosed_singleton.isOpen_compl
  obtain ⟨f,hf,hg⟩ := Access.generic_in_class hu c
  have ha : a ∉ range f := by
    rintro ⟨z,hz⟩
    exact hf.good.inside z (show f z ∈ ({a} : U) from hz)
  obtain ⟨x,y,T,B,hxy⟩ := pair_of_tracks hf.good.imm hg.pairs ha
  obtain ⟨A,D,hA,hD,hx,hy,had⟩ := t2_separation hxy
  obtain ⟨W,hW,hw⟩ := T.shrink hu hf.good hg.pairs
    (hA.inter B.route_compact.isClosed.isOpen_compl) ⟨hx,B.excludes hf.good.imm hxy⟩
  obtain ⟨V,hV,hv⟩ := B.shrink hu hf.good hg.pairs
    (hD.inter T.route_compact.isClosed.isOpen_compl) ⟨hy,T.excludes hf.good.imm hxy.symm⟩
  refine ⟨f,x,y,W,V,hf,had.mono (hW.trans inter_subset_left) (hV.trans inter_subset_left),?_,?_⟩
  · intro Z hz
    apply (hw _ hz).mono
    rintro Q ⟨hQ,hq⟩
    refine ⟨hQ,fun h => ?_⟩
    exact hq.elim (hV h).2 (fun hm => disjoint_left.mp had hm.1 (hV h).1)
  · intro Z hz
    apply (hv _ hz).mono
    rintro Q ⟨hQ,hq⟩
    refine ⟨hQ,fun h => ?_⟩
    exact hq.elim (hW h).2 (fun hm => disjoint_left.mp had (hW h).1 hm.1)

theorem Evaluate.commute (hD : Evaluate D w) (hm : m ≤ 4) (hn : n ≤ 4) :
    Function.Commute (op D m) (op D n) := by
  intro c
  obtain ⟨f,x,y,W,V,hf,hd,hw,hv⟩ := disjoint_windows c
  obtain ⟨r,h⟩ := TestSpheres.scale_exists
  let b := assign w x (pattern m)
  let d := assign w y (pattern n)
  have hW : At ({a}ᶜ) (W.four r b r) (op D m c) :=
    hD.pattern_forward hf.good hw.entry h hm hf
  have hV : At ({a}ᶜ) (V.four r d r) (op D n c) :=
    hD.pattern_forward hf.good hv.entry h hn hf
  have h₁ := hD.pattern_forward hV.good (hw.transfer h d (protect_four hd h d)) h hm hV
  have h₂ := hD.pattern_forward hW.good (hv.transfer h b (protect_four hd.symm h b)) h hn hW
  have he := order_independent hd h b d
  apply h₁.unique h₂
  rw [show assign w x (pattern m) = b from rfl,show assign w y (pattern n) = d from rfl,he]
  exact Joined.refl h₂.good

end SphereQ.Insertion
