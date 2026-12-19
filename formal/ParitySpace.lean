import ParityData

/-!
# The seven faces used in the parity comparison

Two parameters lie in the closed unit interval. Three additional
inequalities order the four preimages by their heights. At a tie the
two adjacent entries can be exchanged. This will pair the boundary
contributions that come from the ordering convention.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

abbrev Wall := Bool ⊕ Bool ⊕ Fin 3

def endAt (b : Bool) : ℝ := if b then 1 else 0
def score (b : Bool) (x : ℝ) : ℝ := if b then 1-x else x

def tests (h : Height) : Wall → E → ℝ
  | .inl b, z => score b z.1
  | .inr (.inl b), z => score b z.2.1
  | .inr (.inr i), z => gap h i z

def block (H : Sheet) (h : Height) := Boundary.cut region (residual H) (tests h)
def edge (H : Sheet) (h : Height) (i : Wall) :=
  Boundary.face region (residual H) (tests h) i

def nodes (z : E) : Fin 4 → S := fun i => radial (z.2.2.1 i)
abbrev I := Icc (0:ℝ) 1

variable {H : Sheet} {h : Height} {z : E} {F G : Movie} {i : Wall} {b : Bool} {x : ℝ}

theorem end_mem (b : Bool) : endAt b ∈ I := by cases b <;> simp [endAt,I]

theorem score_zero : score b x = 0 ↔ x = endAt b := by
  cases b <;> simp [endAt,score,sub_eq_zero]; exact eq_comm

theorem tests_iff (h : Height) (z : E) :
    (∀ i, 0 ≤ tests h i z) ↔ z.1 ∈ I ∧ z.2.1 ∈ I ∧ Monotone (values h z) := by
  constructor
  · intro hs
    refine ⟨⟨hs (.inl false),sub_nonneg.mp (hs (.inl true))⟩,
      ⟨hs (.inr (.inl false)),sub_nonneg.mp (hs (.inr (.inl true)))⟩,?_⟩
    exact Fin.monotone_iff_le_succ.mpr fun i => sub_nonneg.mp (hs (.inr (.inr i)))
  rintro ⟨hs,ht,hv⟩ (b|b|i)
  · cases b
    · exact hs.1
    exact sub_nonneg.mpr hs.2
  · cases b
    · exact ht.1
    exact sub_nonneg.mpr ht.2
  exact sub_nonneg.mpr (hv Fin.castSucc_lt_succ.le)

theorem mem_edge : z ∈ edge H h i ↔ z ∈ block H h ∧ tests h i z = 0 := Iff.rfl

theorem project (hr : z ∈ region) (he : residual H z = 0) :
    (∀ i, unit (nodes z i) = z.2.2.1 i) ∧ Coincidence (H (z.1,z.2.1)) (nodes z) z.2.2.2 := by
  have hs (i : Fin 4) : ‖z.2.2.1 i‖ = 1 := by
    have h₁ : ‖z.2.2.1 i‖^2-1 = 0 := congrArg Prod.fst (congrFun he i)
    nlinarith [norm_nonneg (z.2.2.1 i)]
  have hh (i : Fin 4) : unit (nodes z i) = z.2.2.1 i := by
    rw [nodes,radial_val (hr.1 _),hs,inv_one,one_smul]
  refine ⟨hh,?_,?_⟩
  · exact fun i j hij => hr.2 ((hh i).symm.trans ((congrArg unit hij).trans (hh j)))
  exact fun i => sub_eq_zero.mp (congrArg Prod.snd (congrFun he i))

theorem mem_block : z ∈ block H h ↔
    z ∈ region ∧ residual H z = 0 ∧ z.1 ∈ I ∧ z.2.1 ∈ I ∧ Monotone (values h z) :=
  and_congr_right fun _ => and_congr_right fun _ => tests_iff h z

theorem time_interior (hd : Deformation F G H) (h0 : Free (F 0)) (h1 : Free (F 1))
    (hz : z ∈ block H h) : z.2.1 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hr,he,_,ht,_⟩ := mem_block.mp hz
  have hh := (project hr he).2
  constructor
  · apply ht.1.lt_of_ne
    intro hs
    rw [← hs,hd.start] at hh
    exact h0 _ _ hh
  apply ht.2.lt_of_ne
  intro hs
  rw [hs,hd.finish] at hh
  exact h1 _ _ hh

theorem tie_interior (hg : Generic H h) (hz : z ∈ block H h) {k : Fin 3}
    (hh : gap h k z = 0) : z.1 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hr,he,hs,ht,_⟩ := mem_block.mp hz
  have hn (ha : z.1 = 0 ∨ z.1 = 1) :=
    (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne' (hg.ends z hr ha ht he (sub_eq_zero.mp hh))
  exact ⟨hs.1.lt_of_ne (fun h' => hn (.inl h'.symm)),
    hs.2.lt_of_ne (fun h' => hn (.inr h'))⟩

end SphereQ.Parity
end
#print axioms SphereQ.Parity.project
