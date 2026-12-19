import RelativeNormals

/-!
# Evaluating the two actual terminal weights

The two inner triples of the new endpoint are obtained by the
parameter reflection and transposition. Their local matrices are the
flipped matrices of the earlier endpoint calculation. The indicator
in the ambient-point sum is precisely the corresponding sign test.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology
namespace SphereQ.Relative.Model

def value (a : Fin 3 → ℝ) (L η : ℝ) (f : TripleMap) (c : Fin 3 → ℝ) (σ : ℝ) :=
  diskWeight (60*L) (20*L) f (bubble a L η) c (-σ)

def before (a : Fin 3 → ℝ) (L : ℝ) (c : Fin 3 → ℝ) (σ : ℝ) :=
  diskWeight (60*L) (-20*L) original (initial a L) c (-σ)

variable {L η σ : ℝ} {a c : Fin 3 → ℝ} {f : TripleMap} {p : TripleSource}
  {x : Pt}

theorem term_on (hi : ∀ i, Injective (f i)) (hp : Hit f p x)
    (hd : p ∈ places (firstDomains (60*L))) (a : Fin 3 → ℝ) (η : ℝ) (c : Fin 3 → ℝ) (σ : ℝ) :
    term (sphereBall (60*L)) (firstDomains (60*L)) f (footprint (60*L) (20*L))
      (bubble a L η) c (-σ) x = sgn (ordered f c p).det *
        indicator (sphereBall (60*L)) (footprint (60*L) (20*L)) (bubble a L η) (-σ) x := by
  rw [← (show image3 f p = x from hp 2)]
  exact term_at (fun i => (hi i).injOn) hd hp.difference _ _ _ _ _

theorem eval_three (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hσ : MarkedAdditional.Signs σ) (hi : ∀ i, Injective (f i))
    (hsrc : ∀ p x, Hit f p x → p ∈ places (firstDomains (60*L)))
    (hl : ∀ p x, Hit f p x → x = pole 0 ∨ x = pole L ∨ x = pole (other L))
    {o m q : TripleSource} (h₀ : Hit f o (pole 0)) (h₁ : Hit f m (pole L))
    (h₂ : Hit f q (pole (other L))) (c : Fin 3 → ℝ) :
    value a L η f c σ =
      MarkedLabels.weight L σ (ordered f c o) (ordered f c m) (ordered f c q) := by
  classical
  let S : Finset Pt := {pole 0,pole L,pole (other L)}
  let b := term (sphereBall (60*L)) (firstDomains (60*L)) f (footprint (60*L) (20*L))
    (bubble a L η) c (-σ)
  have hs : support b ⊆ ↑S := by
    intro x hx
    have hh : Common (firstDomains (60*L)) f x := by
      by_contra hn
      exact hx (if_neg hn)
    obtain ⟨p,_,hz,hx'⟩ := (common_iff _ _ _).mp hh
    simpa [S] using hl p x ((hit_iff _ _ _).mpr ⟨hz,hx'⟩)
  have hm : pole L ≠ pole (other L) := by
    intro h
    exact (other_bounds hL).2.ne' (congrArg Prod.fst h)
  have hn : pole 0 ∉ ({pole L,pole (other L)} : Finset Pt) := by
    simp [pole,hL.ne,(other_bounds hL).1.ne]
  have step (p : TripleSource) (t : ℝ) (h : Hit f p (pole t)) :
      b (pole t) = sgn (ordered f c p).det * positive a L η σ t :=
    term_on hi h (hsrc _ _ h) a η c σ
  obtain ⟨hO,hP,hQ⟩ := positive_eq ha hL he hσ
  change (∑ᶠ x, b x) = _
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold S
  rw [Finset.sum_insert hn,Finset.sum_insert (by simpa using hm),Finset.sum_singleton,
    step _ _ h₀,step _ _ h₁,step _ _ h₂,hO,hP,hQ]
  simp only [MarkedLabels.weight,contrib,add_assoc]

theorem inner_poles (hL : 0 < L) : inside L (pole L) ∧ inside L (pole (other L)) := by
  constructor
  · simp [inside,normSq]
    positivity
  change (other L-L)^2+(other L-L)^2+(other L-L)^2 ≤ _
  unfold other
  linarith [sq_nonneg L]

theorem swap_sources (hL : 0 < L) (he : widthOK L η) (hp : Hit (swapped L η) p x) :
    p ∈ places (firstDomains (60*L)) := by
  intro i
  rw [firstDomains,← swapped_inside hL he i,hp i]
  exact all_inside hL ((tips_hit hL he x).mp ((swapped_hits hL he x).mp ⟨p,hp⟩))

theorem actual_weights (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hσ : MarkedAdditional.Signs σ) (hc : c 0 = c 1)
    (hp : Hit (tips L η) p (pole (other L))) :
    let O := ordered (tips L η) c (fun _ => 0)
    let P := ordered (tips L η) c (fun _ => center L)
    let Q := ordered (tips L η) c p
    value a L η (tips L η) c σ = MarkedLabels.weight L σ O P Q ∧
    value a L η (swapped L η) c σ =
      MarkedLabels.weight L σ O (MarkedLabels.flip P) (MarkedLabels.flip Q) := by
  dsimp only
  refine ⟨eval_three ha hL he hσ (tips_inj hL he) (fun _ _ => tips_sources hL he)
    (fun p x h => (tips_hit hL he x).mp ⟨p,h⟩) (old_hit hL he) (mark_hit hL he) hp c,?_⟩
  have hP := (exchanged_hit (η := η) hL (inner_poles hL).1
    (exchange L (fun _ => center L))).mpr (by rw [exchange_inverse]; exact mark_hit hL he)
  have hQ := (exchanged_hit (η := η) hL (inner_poles hL).2 (exchange L p)).mpr
    (by rw [exchange_inverse];exact hp)
  rw [eval_three ha hL he hσ (swapped_inj hL he) (fun _ _ => swap_sources hL he)
    (fun p x h => (tips_hit hL he x).mp ((swapped_hits hL he x).mp ⟨p,h⟩))
      (swapped_origin hL he) hP hQ c,
    swapped_origin_rows hL he,swapped_rows hL he hP (inner_poles hL).1 hc,
    swapped_rows hL he hQ (inner_poles hL).2 hc,exchange_inverse,exchange_inverse]

theorem swap_delta (ha : signOK a) (hL : 0 < L) (he : widthOK L η)
    (hσ : MarkedAdditional.Signs σ) (hc : ∀ i, c i ≠ 0) (hm : c 0 = c 1) :
    before a L c σ = sgn (κ c) * (if σ = -1 then 1 else 0) ∧
    value a L η (tips L η) c σ = before a L c σ ∧
    value a L η (swapped L η) c σ - before a L c σ = 2 * σ * sgn (κ c) ∧
    value a L η (swapped L η) c σ ≠ before a L c σ := by
  obtain ⟨p,⟨hp,hi,hn⟩,_⟩ := changed_weight hL (ChartMovie.fine he) c hc hσ
  have ht : Hit (tips L η) p (pole (other L)) := by rw [tips_family hL he]; exact hp
  obtain ⟨ho,hs⟩ := actual_weights ha hL he hσ hm ht
  have hd := (signed_check hL (ChartMovie.fine he) c hp hσ).2
  have heq : before a L c σ = value a L η (tips L η) c σ :=
    actual_agreement ha hL he hc (MarkedAdditional.sign_neg hσ)
  rw [heq,ho,hs,tips_family hL he]
  exact ⟨hi,rfl,hd,hn⟩

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.swap_delta
