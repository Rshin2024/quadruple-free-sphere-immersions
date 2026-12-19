import ParityTies
import Mathlib.Data.Fin.Tuple.Sort

/-! # Each ordinary endpoint event appears exactly once in the ordered count -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Parity
open Loops

variable {H : Sheet} {h : Height} {z z' : E} {F G M : Movie}
  {b : Bool} {i : Fin 3}

theorem end_spec (hz : z ∈ edge H h (.inl b)) :
    z.1 = endAt b ∧ z ∈ region ∧ residual H z = 0 ∧ z.2.1 ∈ I ∧ Monotone (values h z) := by
  obtain ⟨he,hs⟩ := mem_edge.mp hz
  obtain ⟨hr,h₁,_,ht,hv⟩ := mem_block.mp he
  exact ⟨score_zero.mp hs,hr,h₁,ht,hv⟩

theorem edge_time (he : ∀ t, H (endAt b,t) = M t) (hz : z ∈ edge H h (.inl b)) :
    z.2.1 ∈ times M 0 1 := by
  obtain ⟨hs,hr,hg,ht,_⟩ := end_spec hz
  have hh := (project hr hg).2
  rw [hs,he] at hh
  exact ⟨ht,fun hf => hf _ _ hh⟩

theorem equal_nodes (hg : Generic H h) (hz : z ∈ edge H h (.inl b))
    (hz' : z' ∈ edge H h (.inl b)) (ht : z.2.1 = z'.2.1)
    (hr : range (nodes z) = range (nodes z')) : z.2.2.1 = z'.2.2.1 := by
  obtain ⟨hs,hu,he,hI,hm⟩ := end_spec hz
  obtain ⟨hs',hu',he',_,hm'⟩ := end_spec hz'
  have hi := hg.ends z hu (by rw [hs]; cases b <;> simp [endAt]) hI he
  have hh (i : Fin 4) : ∃ j, nodes z j = nodes z' i :=
    (show nodes z' i ∈ range (nodes z) by rw [hr];exact mem_range_self _)
  choose σ hσ using hh
  have hiσ : Injective σ := by
    intro i j e
    exact (project hu' he').2.1
      ((hσ i).symm.trans ((congrArg (nodes z) e).trans (hσ j)))
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective σ (show Bijective σ from
    ⟨hiσ,Finite.surjective_of_injective hiσ⟩)
  have hx (i : Fin 4) : z.2.2.1 (π i) = z'.2.2.1 i :=
    ((project hu he).1 _).symm.trans
      ((congrArg unit (hσ i)).trans ((project hu' he').1 i))
  have hv : values h z ∘ π = values h z' := by
    funext i
    simp only [values,comp_apply,hx,ht,hs,hs']
  have hmo : Monotone (values h z ∘ π) := by rwa [hv]
  have hπ : values h z ∘ π = values h z :=
    Tuple.unique_monotone (f:=values h z) (σ:=π) (τ:=Equiv.refl _) hmo hm
  funext i
  have hi' : π i = i := hi (congrFun hπ i)
  exact (congrArg z.2.2.1 hi'.symm).trans (hx i)

theorem edge_unique (hg : Generic H h) (he : ∀ t, H (endAt b,t) = M t)
    (hm : TransverseOn M 0 1) (hz : z ∈ edge H h (.inl b))
    (hz' : z' ∈ edge H h (.inl b)) (ht : z.2.1 = z'.2.1) : z = z' := by
  obtain ⟨y,p,A,ho⟩ := hm _ (edge_time he hz)
  obtain ⟨hs,hr,hq,_,_⟩ := end_spec hz
  obtain ⟨hs',hr',hq',_,_⟩ := end_spec hz'
  have h₁ := (project hr hq).2
  have h₂ := (project hr' hq').2
  rw [hs,he] at h₁
  rw [hs',he,← ht] at h₂
  obtain ⟨hy,hp⟩ := same_preimages ho h₁
  obtain ⟨hy',hp'⟩ := same_preimages ho h₂
  exact Prod.ext (hs.trans hs'.symm) (Prod.ext ht (Prod.ext
    (equal_nodes hg hz hz' ht (hp.trans hp'.symm)) (hy.trans hy'.symm)))

theorem event_lift (h : Height) (he : ∀ t, H (endAt b,t) = M t)
    (hm : TransverseOn M 0 1) (t : ℝ) (ht : t ∈ times M 0 1) :
    ∃ z ∈ edge H h (.inl b), z.2.1 = t := by
  obtain ⟨y,p,A,ho⟩ := hm t ht
  let v : Raw := ((endAt b,t),p)
  have hp : v ∈ coincidenceSet H := by
    change Coincidence (H (endAt b,t)) p (H (endAt b,t) (p 0))
    rw [he,ho.value]
    exact ⟨ho.distinct,ho.value⟩
  obtain ⟨hr,hg⟩ := record_facts hp
  let z := record H v
  let σ := Tuple.sort (values h z)
  refine ⟨permute z σ,mem_edge.mpr ⟨permute_ok hr hg (end_mem b) ht.1
    (Tuple.monotone_sort _),?_⟩,rfl⟩
  exact score_zero.mpr (show (permute z σ).1 = endAt b from rfl)

theorem count_edge (hg : Generic H h) (he : ∀ t, H (endAt b,t) = M t)
    (hm : TransverseOn M 0 1) :
    (edge H h (.inl b)).ncard = (times M 0 1).ncard :=
  ncard_congr (fun z _ => z.2.1) (fun _ => edge_time he)
    (fun _ _ => edge_unique hg he hm) (fun t ht => by obtain ⟨z,hz,hz'⟩ := event_lift h he hm t ht; exact ⟨z,hz,hz'⟩)

theorem Packet.parity (P : Packet F G H h) :
    (times F 0 1).ncard % 2 = (times G 0 1).ncard % 2 := by
  have hh := P.ends_equal
  rw [count_edge (b:=false) P.ordered P.movie.left P.transverse,
    count_edge (b:=true) P.ordered P.movie.right P.other] at hh
  exact (ZMod.val_natCast _ _).symm.trans ((congrArg ZMod.val hh).trans (ZMod.val_natCast _ _))

end SphereQ.Parity
end
#print axioms SphereQ.Parity.Packet.parity
