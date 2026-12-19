import RelativeMotion

/-!
# The relative intersection number

The sum is indexed by points of the ambient ball. The determinants
use derivatives of the actual disk maps, with the orientation factors
of the first three disks. The fourth orientation selects its positive
path component. No counting data or restrictions on intermediate
multiplicities are part of the endpoint hypotheses.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open scoped ContDiff Topology
namespace SphereQ.Relative

structure Endpoint (B : Set Pt) (d : Supports) (f : TripleMap)
    (u k : Set Plane) (g : Plane → Pt) : Prop where
  embedded : ∀ i, InjOn (f i) (d i)
  fourth : Embedded B u k g
  transverse : ∀ p ∈ places d, difference f p = 0 →
    (ordered f (fun _ => 1) p).det ≠ 0

open Classical in
def sources (d : Supports) (f : TripleMap) (x : Pt) : TripleSource :=
  if h : Common d f x then ((common_iff d f x).mp h).choose else 0

open Classical in
def term (B : Set Pt) (d : Supports) (f : TripleMap) (u : Set Plane) (g : Plane → Pt)
    (c : Fin 3 → ℝ) (ε : ℝ) (x : Pt) :=
  if Common d f x then
    sgn (ordered f c (sources d f x)).det * indicator B u g ε x else 0

def weight (B : Set Pt) (d : Supports) (f : TripleMap) (u : Set Plane) (g : Plane → Pt)
    (c : Fin 3 → ℝ) (ε : ℝ) := ∑ᶠ x, term B d f u g c ε x

variable {B : Set Pt} {d : Supports} {f : TripleMap}
  {u k : Set Plane} {g : Plane → Pt} {p q : TripleSource} {x : Pt} {c : Fin 3 → ℝ}
  {s : Finset TripleSource}

theorem sources_spec (h : Common d f x) :
    sources d f x ∈ places d ∧ difference f (sources d f x) = 0 ∧
      image3 f (sources d f x) = x := by
  rw [sources,dif_pos h]
  exact ((common_iff d f x).mp h).choose_spec

theorem unique_triple (hi : ∀ i, InjOn (f i) (d i))
    (hp : p ∈ places d) (hz : difference f p = 0) (hq : q ∈ places d)
    (he : difference f q = 0) (hx : image3 f p = image3 f q) : p = q := by
  funext i
  exact hi i (hp i) (hq i) (((difference_zero _ _).mp hz i).trans
    (hx.trans ((difference_zero _ _).mp he i).symm))

theorem sources_at (hi : ∀ i, InjOn (f i) (d i))
    (hp : p ∈ places d) (hz : difference f p = 0) : sources d f (image3 f p) = p := by
  obtain ⟨h₁,h₂,h₃⟩ := sources_spec ((common_iff _ _ _).mpr ⟨p,hp,hz,rfl⟩)
  exact unique_triple hi h₁ h₂ hp hz h₃

theorem term_at (hi : ∀ i, InjOn (f i) (d i))
    (hp : p ∈ places d) (hz : difference f p = 0)
    (B : Set Pt) (u : Set Plane) (g : Plane → Pt) (c : Fin 3 → ℝ) (ε : ℝ) :
    term B d f u g c ε (image3 f p) = sgn (ordered f c p).det *
      indicator B u g ε (image3 f p) := by
  rw [term,if_pos ((common_iff _ _ _).mpr ⟨p,hp,hz,rfl⟩),sources_at hi hp hz]

theorem common_list (hs : Simple eThree (places d) (difference f) s) :
    {x | Common d f x} = image3 f '' (↑s : Set TripleSource) := by
  ext x
  rw [mem_ofPred_eq,common_iff]
  exact ⟨fun ⟨p,hp,hz,he⟩ => ⟨p,(hs.roots p).mpr ⟨hp,hz⟩,he⟩,
    fun ⟨p,hp,he⟩ => ⟨p,((hs.roots p).mp hp).1,((hs.roots p).mp hp).2,he⟩⟩

theorem sum_world (hi : ∀ i, InjOn (f i) (d i)) (hs : Simple eThree (places d) (difference f) s)
    (B : Set Pt) (u : Set Plane) (g : Plane → Pt) (c : Fin 3 → ℝ) (ε : ℝ) :
    weight B d f u g c ε =
      ∑ p ∈ s, sgn (ordered f c p).det * indicator B u g ε (image3 f p) := by
  classical
  have hx : support (term B d f u g c ε) ⊆ ↑(s.image (image3 f)) := by
    rw [Finset.coe_image,← common_list hs]
    intro x hx
    by_contra hn
    exact hx (if_neg hn)
  have hm : InjOn (image3 f) (↑s : Set TripleSource) :=
    fun p hp q hq => unique_triple hi ((hs.roots _).mp hp).1 ((hs.roots _).mp hp).2
      ((hs.roots _).mp hq).1 ((hs.roots _).mp hq).2
  rw [weight,finsum_eq_sum_of_support_subset _ hx,Finset.sum_image hm]
  exact Finset.sum_congr rfl fun p hp => term_at hi
    ((hs.roots _).mp hp).1 ((hs.roots _).mp hp).2 B u g c ε

def orientFactor (c : Fin 3 → ℝ) := sgn (κ c)

theorem orient_sq (hc : ∀ i, c i ≠ 0) : orientFactor c * orientFactor c = 1 := by
  have hh : κ c ≠ 0 := mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)
  rcases hh.lt_or_gt with h|h <;> simp [orientFactor,sgn,h,h.not_gt]

theorem orient_weight (hi : ∀ i, InjOn (f i) (d i))
    (hd : ∀ i, ∀ p ∈ d i, DifferentiableAt ℝ (f i) p)
    (hs : Simple eThree (places d) (difference f) s) (hc : ∀ i, c i ≠ 0)
    (B : Set Pt) (u : Set Plane) (g : Plane → Pt) (ε : ℝ) :
    ∑ p ∈ s, sgn (jac eThree (difference f) p) * (ε * indicator B u g ε (image3 f p)) =
      ε * orientFactor c * weight B d f u g c ε := by
  rw [sum_world hi hs,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [ordered_jac (fun i => hd _ _ (((hs.roots p).mp hp).1 i)),MarkedAdditional.product_sgn]
  generalize sgn (jac eThree (difference f) p) = j
  generalize indicator B u g ε (image3 f p) = I
  change j * (ε * I) = ε * orientFactor c * (orientFactor c * j * I)
  calc
    _ = orientFactor c * orientFactor c * (j * (ε * I)) := by rw [orient_sq hc,one_mul]
    _ = _ := by ring

variable {D K : Domains} {F : TripleFilm} {U C : Set Params} {G : Params → Pt}
  {t ε : ℝ} {a : Pt}

def BoundaryEnd (B : Set Pt) (D : Domains) (F : TripleFilm)
    (U C : Set Params) (G : Params → Pt) (t : ℝ) :=
  Endpoint B (domains D t) (sheets F t) (region U t) (region C t) (slice G t)

def W (B : Set Pt) (D : Domains) (F : TripleFilm)
    (U : Set Params) (G : Params → Pt) (c : Fin 3 → ℝ) (ε t : ℝ) :=
  weight B (domains D t) (sheets F t) (region U t) (slice G t) c ε

theorem Motion.differentiable (h : Motion B D K F U C G) (ht : t ∈ time)
    (i) (p) (hp : p ∈ domains D t i) : DifferentiableAt ℝ (sheets F t i) p := by
  have hi := (h.first i).at_time ht
  exact (hi.smooth.contDiffAt (hi.opened.mem_nhds hp)).differentiableAt (by simp)

theorem Motion.end_simple (h : Motion B D K F U C G) (ht : t ∈ time)
    (he : BoundaryEnd B D F U C G t) :
    ∃ s, Simple eThree (places (domains D t)) (difference (sheets F t)) s := by
  have hu : IsOpen (region (joint D) t) := h.opened.preimage (continuous_id.prodMk continuous_const)
  have hs : ContDiffOn ℝ ∞ (slice (equations F) t) (region (joint D) t) :=
    h.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => hx)
  have hm : {p | p ∈ places (domains D t) ∧ difference (sheets F t) p = 0} =
      region (tracer (joint D) (equations F)) t := by
    ext p
    exact ⟨fun h' => ⟨h'.1,h'.2,ht⟩,fun h' => ⟨h'.1,h'.2.1⟩⟩
  refine simple_finite hu hs (hm.symm ▸ compact_region h.compact t) ?_
  intro p hp hz
  rw [difference_jac (fun i => h.differentiable ht _ _ (hp i))]
  exact he.transverse p hp hz

theorem Motion.end_count (h : Motion B D K F U C G) (ht : t ∈ time)
    (he : BoundaryEnd B D F U C G t) (hc : ∀ i, c i ≠ 0)
    (ha : Side B (region U t) (slice G t) (-ε) a) :
    Count eThree (places (domains D t)) (difference (sheets F t)) (image3 (sheets F t))
      B (region U t) (slice G t) a (ε * orientFactor c * W B D F U G c ε t) := by
  obtain ⟨s,hs⟩ := h.end_simple ht he
  let w := fun p => ε * indicator B (region U t) (slice G t) ε (image3 (sheets F t) p)
  refine ⟨s,w,hs,?_,orient_weight he.embedded (h.differentiable ht) hs hc B _ _ ε⟩
  intro p hp
  obtain ⟨hd,hz⟩ := (hs.roots p).mp hp
  exact he.fourth.walk h.room ha ⟨(h.first 2).inside (p 2,t) (hd 2) ht,
    h.safe t ht _ ((common_iff _ _ _).mpr ⟨p,hd,hz,rfl⟩)⟩

theorem Motion.invariant (h : Motion B D K F U C G)
    (h₀ : BoundaryEnd B D F U C G 0) (h₁ : BoundaryEnd B D F U C G 1)
    (hc : ∀ i, c i ≠ 0)
    (ha : ∀ t ∈ time, a ∈ air B (region U t) (slice G t))
    (ha₀ : Side B (region U 0) (slice G 0) (-ε) a)
    (ha₁ : Side B (region U 1) (slice G 1) (-ε) a) :
    W B D F U G c ε 0 = W B D F U G c ε 1 := by
  have hε : ε ≠ 0 := neg_ne_zero.mp (MarkedAdditional.sign_ne ha₀.sign)
  apply mul_left_cancel₀ (mul_ne_zero hε (sgn_nonzero c hc))
  exact (h.study ha).conserve (h.end_count ⟨le_rfl,zero_le_one⟩ h₀ hc ha₀)
    (h.end_count ⟨zero_le_one,le_rfl⟩ h₁ hc ha₁)

end SphereQ.Relative
end
#print axioms SphereQ.Relative.Motion.invariant
