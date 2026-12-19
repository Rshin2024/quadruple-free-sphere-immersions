import ParityWalls

/-!
# Pairing order ties

The ordered points themselves are distinct. Even when the corresponding
heights coincide, exchanging adjacent entries acts without fixed points.
-/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

variable {H : Sheet} {h : Height} {z : E} {F G : Movie}
  {b : Bool} {i k : Fin 3} {σ : Equiv.Perm (Fin 4)}

def permute (z : E) (σ : Equiv.Perm (Fin 4)) : E :=
  (z.1,z.2.1,z.2.2.1 ∘ σ,z.2.2.2)

theorem values_permute (h : Height) (z : E) (σ : Equiv.Perm (Fin 4)) :
    values h (permute z σ) = values h z ∘ σ := rfl

theorem permute_ok (hr : z ∈ region) (he : residual H z = 0)
    (ha : z.1 ∈ I) (hb : z.2.1 ∈ I) (hm : Monotone (values h z ∘ σ)) :
    permute z σ ∈ block H h :=
  mem_block.mpr ⟨⟨fun _ => hr.1 _,hr.2.comp σ.injective⟩,
    funext (fun j => congrFun he (σ j)),ha,hb,hm⟩

def exchange (k : Fin 3) (z : E) := permute z (Equiv.swap k.castSucc k.succ)

theorem exchange_values (he : gap h k z = 0) :
    values h (exchange k z) = values h z := by
  have hh : values h z k.succ = values h z k.castSucc := sub_eq_zero.mp he
  rw [exchange,values_permute]
  funext i
  by_cases hi : i = k.castSucc
  · rw [hi,comp_apply,Equiv.swap_apply_left,hh]
  by_cases hi' : i = k.succ
  · rw [hi',comp_apply,Equiv.swap_apply_right,hh]
  rw [comp_apply,Equiv.swap_apply_of_ne_of_ne hi hi']

theorem exchange_edge (he : z ∈ edge H h (.inr (.inr k))) :
    exchange k z ∈ edge H h (.inr (.inr k)) := by
  obtain ⟨hz,he⟩ := mem_edge.mp he
  have hv := exchange_values (h:=h) (z:=z) (k:=k) he
  obtain ⟨hr,hr',ha,hb,hm⟩ := mem_block.mp hz
  refine mem_edge.mpr ⟨permute_ok hr hr' ha hb ?_,?_⟩
  · change Monotone (values h (exchange k z))
    rwa [hv]
  change gap h k (exchange k z) = 0
  rw [gap,hv]
  exact he

theorem exchange_ne (hr : z ∈ region) (k : Fin 3) : exchange k z ≠ z := by
  intro he
  have e := congrArg (fun w : E => w.2.2.1 k.castSucc) he
  change z.2.2.1 (Equiv.swap k.castSucc k.succ k.castSucc) = _ at e
  rw [Equiv.swap_apply_left] at e
  exact (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne' (hr.2 e)

theorem exchange_exchange (k : Fin 3) (z : E) : exchange k (exchange k z) = z := by
  unfold exchange permute
  simp only [comp_def,Equiv.swap_apply_self]

theorem Packet.even_edge (P : Packet F G H h) (k : Fin 3) :
    ((edge H h (.inr (.inr k))).ncard : ZMod 2) = 0 := by
  classical
  have hf := P.finite (.inr (.inr k))
  have hs : (∑ _z ∈ hf.toFinset, (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun z _ => exchange k z)
      (fun _ _ => by decide) ?_ ?_ (fun z _ => exchange_exchange k z)
    · intro z hz _
      exact exchange_ne (mem_edge.mp (hf.mem_toFinset.mp hz)).1.1 k
    intro z hz
    exact hf.mem_toFinset.mpr (exchange_edge (hf.mem_toFinset.mp hz))
  rw [ncard_eq_toFinset_card _ hf]
  simpa using hs

theorem Packet.time_empty (P : Packet F G H h) (b : Bool) :
    edge H h (.inr (.inl b)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z he
  exact P.no_time he.1 b he.2

theorem Packet.ends_equal (P : Packet F G H h) :
    ((edge H h (.inl false)).ncard : ZMod 2) = (edge H h (.inl true)).ncard := by
  have hh := P.balance
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool] at hh
  simp only [P.even_edge,P.time_empty,ncard_empty,Nat.cast_zero,Finset.sum_const_zero,add_zero]
    at hh
  have he := eq_neg_of_add_eq_zero_left hh
  have hneg (z : ZMod 2) : -z = z := by revert z;decide
  rw [hneg] at he
  exact he.symm

end SphereQ.Parity
end
#print axioms SphereQ.Parity.Packet.ends_equal
