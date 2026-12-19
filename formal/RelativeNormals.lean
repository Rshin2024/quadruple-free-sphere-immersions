import RelativeSwap

/-!
# Normals of the reconnected disks

The source reflection has derivative diag(1,-1). The middle disk
uses the reverse cyclic convention. For matching coorientations the
two reversals cancel, giving exactly the row transposition in the
ordered determinant at the two inner triples.
-/

noncomputable section
open Set Function Filter MarkedLabels MarkedDisks
open ChartMovie (signOK widthOK)
open scoped ContDiff Topology Real
namespace SphereQ.Relative.Model

variable {L η : ℝ} {a c : Fin 3 → ℝ} {x : Pt} {p : TripleSource}

theorem first_germ (hL : 0 < L) (he : widthOK L η) (hp : Hit (swapped L η) p x)
    (hx : inside L x) :
    swapped L η 0 =ᶠ[𝓝 (p 0)] tips L η 1 ∘ reflect L := by
  have h₀ : inside L (tips L η 0 (p 0)) := by
    rw [inside,← swapped_radius,hp 0]
    exact hx
  filter_upwards [((tips_regular hL he 0).1.continuous.tendsto (p 0)).eventually
    (twist_germ hL h₀)] with q hq
  exact hq.trans (exchange_first L η q)

theorem second_germ (hL : 0 < L) (he : widthOK L η) (hp : Hit (swapped L η) p x)
    (hx : inside L x) :
    swapped L η 1 =ᶠ[𝓝 (p 1)] tips L η 0 ∘ reflect L := by
  have h₀ : inside L (tips L η 1 (p 1)) := by
    rw [inside,← swapped_radius,hp 1]
    exact hx
  filter_upwards [((tips_regular hL he 1).1.continuous.tendsto (p 1)).eventually
    (twist_germ hL h₀)] with q hq
  exact hq.trans (exchange_second L η q)

theorem flip_cross (a b : Pt) :
    MarkedLabels.cross a (-b) = MarkedLabels.cross b a ∧
      MarkedLabels.cross (-b) a = MarkedLabels.cross a b := by
  constructor <;> ext <;> simp [MarkedLabels.cross] <;> ring

theorem exchanged_normals (hL : 0 < L) (he : widthOK L η) (hp : Hit (swapped L η) p x)
    (hx : inside L x) :
    normal (swapped L η) 0 (p 0) = normal (tips L η) 1 (reflect L (p 0)) ∧
    normal (swapped L η) 1 (p 1) = normal (tips L η) 0 (reflect L (p 1)) ∧
    normal (swapped L η) 2 (p 2) = normal (tips L η) 2 (p 2) := by
  have hm (i q) : fderiv ℝ (tips L η i ∘ reflect L) q =
      (fderiv ℝ (tips L η i) (reflect L q)).comp mirror :=
    (((tips_regular hL he i).1.differentiable (by simp) (reflect L q)).hasFDerivAt.comp _
      (reflect_deriv L q)).fderiv
  refine ⟨?_,?_,rfl⟩
  · rw [normal,normal,(first_germ hL he hp hx).fderiv_eq,hm,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mirror_basis.1,
      mirror_basis.2,map_neg]
    exact (flip_cross _ _).1
  rw [normal,normal,(second_germ hL he hp hx).fderiv_eq,hm,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mirror_basis.1,
    mirror_basis.2,map_neg]
  exact (flip_cross _ _).2

theorem swapped_rows (hL : 0 < L) (he : widthOK L η) (hp : Hit (swapped L η) p x)
    (hx : inside L x) (hc : c 0 = c 1) :
    ordered (swapped L η) c p = MarkedLabels.flip (ordered (tips L η) c (exchange L p)) := by
  obtain ⟨h₀,h₁,h₂⟩ := exchanged_normals hL he hp hx
  simp only [ordered,rows,h₀,h₁,h₂,hc]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem origin_germs (hL : 0 < L) (he : widthOK L η) (i : Fin 3) :
    swapped L η i =ᶠ[𝓝 (0:Plane)] tips L η i := by
  have h₀ := (old_hit hL he) i
  have hm := (tips_regular hL he i).1.continuous.tendsto 0
  rw [show tips L η i 0 = pole 0 from h₀] at hm
  rw [swapped]
  split
  · exact EventuallyEq.rfl
  exact hm.eventually (twist_origin hL π)

theorem swapped_origin (hL : 0 < L) (he : widthOK L η) :
    Hit (swapped L η) (fun _ => 0) (pole 0) :=
  fun i => (origin_germs hL he i).self_of_nhds.trans (old_hit hL he i)

theorem swapped_origin_rows (hL : 0 < L) (he : widthOK L η) (c : Fin 3 → ℝ) :
    ordered (swapped L η) c (fun _ => 0) = ordered (tips L η) c (fun _ => 0) := by
  have hn (i) : normal (swapped L η) i 0 = normal (tips L η) i 0 := by
    rw [normal,normal,(origin_germs hL he i).fderiv_eq]
  simp only [ordered,hn]

theorem swapped_inj (hL : 0 < L) (he : widthOK L η) (i) : Injective (swapped L η i) :=
  (swapped_regular hL he i).2.1

theorem swapped_hits (hL : 0 < L) (he : widthOK L η) (x : Pt) :
    (∃ p, Hit (swapped L η) p x) ↔ ∃ p, Hit (tips L η) p x := by
  by_cases hx : inside L x
  · constructor
    · exact fun ⟨p,hp⟩ => ⟨_,(exchanged_hit hL hx p).mp hp⟩
    rintro ⟨q,hq⟩
    exact ⟨exchange L q,(exchanged_hit hL hx _).mpr (by rwa [exchange_inverse])⟩
  constructor
  · exact fun ⟨p,hp⟩ => ⟨p,(outside_hit hL he hx hp).1⟩
  rintro ⟨p,hp⟩
  rw [tips_family hL he] at hp
  have ht : x ∈ three (MarkedRound.family hL (ChartMovie.fine he)) :=
    ⟨⟨_,hp 0⟩,⟨_,hp 1⟩,⟨_,hp 2⟩⟩
  rw [(outside_three _ hx).mp ht]
  exact ⟨_,swapped_origin hL he⟩

theorem swapped_transverse (ha : signOK a) (hL : 0 < L) (he : widthOK L η) :
    Transverse (60*L) (20*L) (swapped L η) (bubble a L η) := by
  refine ⟨fun i => (swapped_inj hL he i).injOn,(bubble_regular ha hL he).2.1.injOn,
    fun p _ => (bubble_regular ha hL he).2.2 p,?_⟩
  intro p _ hz
  let x := image3 (swapped L η) p
  have hp : Hit (swapped L η) p x := (hit_iff _ _ _).mpr ⟨hz,rfl⟩
  by_cases hx : inside L x
  · have ht := (exchanged_hit hL hx p).mp hp
    rw [swapped_rows hL he hp hx rfl,det_flip]
    exact neg_ne_zero.mpr (tips_det_ne hL he ht)
  have ho : x = pole 0 := (outside_hit hL he hx hp).2
  rw [ho] at hp
  rw [hp.eq (swapped_origin hL he) (swapped_inj hL he),swapped_origin_rows hL he]
  exact tips_det_ne hL he (old_hit hL he)

theorem swapped_safe (ha : signOK a) (hL : 0 < L) (he : widthOK L η) (x : Pt)
    (h : ∀ i, x ∈ range (swapped L η i)) : x ∉ range (bubble a L η) := by
  choose p hp using h
  obtain ⟨q,hq⟩ := (swapped_hits hL he x).mp ⟨p,hp⟩
  rw [← finish_last ha hL he]
  apply no_four_world (ChartMovie.local_comparison hL he ha)
  intro i
  rw [finish_first ha hL he]
  exact ⟨q i,hq i⟩

end SphereQ.Relative.Model
end
#print axioms SphereQ.Relative.Model.swapped_rows
