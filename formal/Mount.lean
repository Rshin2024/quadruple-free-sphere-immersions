import MountPassage

/-!
# The connected mounted tests at an arbitrary pointed class

The base immersion and supporting wall are chosen once. Both smooth
movies, every orientation choice, and every ordering of an event use
the very same wall and original sphere. The four-test joins the initial
class on every negative slice. The five-test is closed and starts in
that class.
-/

noncomputable section
namespace Mount
open Set Filter Topology
open TestSpheres (Pt Scale eligible)
open SphereQ (S Map Classes At)

theorem in_class (a : Pt) (c : Classes ({a}ᶜ)) :
    ∃ (f : Map) (x : S) (W : Window f x ({a}ᶜ)),
      At ({a}ᶜ) f c ∧ SphereQ.Access.Generic f ∧ W.Entry a := by
  obtain ⟨f,hf,hg⟩ := SphereQ.Access.generic_in_class isClosed_singleton.isOpen_compl c
  have ha : a ∉ range f := by
    rintro ⟨y,hy⟩
    exact hf.good.inside y (show f y ∈ ({a} : Set Pt) from hy)
  obtain ⟨x,C,e,R,hR,_,_,hw⟩ :=
    SphereQ.Access.mounting_windows isClosed_singleton.isOpen_compl hf.good hg.pairs ha
  obtain ⟨W,hC,hL,he,hA⟩ := hw (R/2) ⟨half_pos hR,half_lt_self hR⟩
  refine ⟨f,x,W,hf,hg,?_⟩
  rw [← hC,← hL,← he] at hA
  exact hA.ball

theorem tests (a : Pt) (c : Classes ({a}ᶜ)) :
    ∃ (f : Map) (x : S) (W : Window f x ({a}ᶜ)), At ({a}ᶜ) f c ∧ W.Entry a ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), Scale r ∧ ∀ b : Signs,
      SphereQ.Regular (W.four r b) ∧
      SphereQ.TransverseOn (W.four r b) (-r) r ∧
      SphereQ.singular (W.four r b) = {0} ∧
      (∀ t < 0, At ({a}ᶜ) (W.four r b t) c) ∧
      SphereQ.Regular (W.five r b) ∧
      SphereQ.TransverseOn (W.five r b) 0 (805*r) ∧
      (SphereQ.times (W.five r b) 0 (805*r)).ncard = 10 ∧
      W.five r b (805*r) = W.five r b 0 ∧
      At ({a}ᶜ) (W.five r b 0) c := by
  obtain ⟨f,x,W,hf,_,ha⟩ := in_class a c
  refine ⟨f,x,W,hf,ha,?_⟩
  filter_upwards [TestSpheres.scales] with r h
  exact ⟨h,fun b => ⟨W.four_regular hf.good.imm h b,W.four_transverse hf.good h b _ _,
    W.four_times hf.good.free h b,fun _ ht => hf.transport (W.four_start hf.good h b ht).symm,
    W.five_regular hf.good.imm h b,W.five_transverse hf.good h b _ _,
    W.five_interval_count hf.good.free h b,W.five_closed h b,
    hf.transport (W.five_start hf.good h b).symm⟩⟩

end Mount
end
#print axioms Mount.tests
#print axioms Mount.Window.four_cross
#print axioms Mount.Window.five_cross
#print axioms Mount.Window.four_access
#print axioms Mount.Window.five_access
#print axioms Mount.Window.signed_preimage
#print axioms Mount.Window.remove_all
