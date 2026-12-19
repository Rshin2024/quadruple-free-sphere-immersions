import LobesRelative

/-!
# Two paths with identical moving halves

The first cap is straightened with the opposite hemisphere fixed.
Changing the fixed hemisphere gives the second path. All motion is
strictly separated in target height from the open lower hemisphere.
-/

noncomputable section
namespace SphereQ.Lobes
open Set Filter Topology Function
open scoped ContDiff Manifold

structure CapPath (f g : Map) (H : Movie) : Prop where
  regular : Regular H
  left : H 0 = f
  right : H 1 = g
  fixed : ∀ t x, lat x ≤ 1/16 → H t x = f x
  lower : ∀ x, lat x ≤ 0 → 0 ≤ (f x).1
  upper : ∀ t x, 1/16 ≤ lat x → (H t x).1 ≤ -1/128

theorem split_low {x : S} (hx : lat x ≤ 0) : 0 ≤ (splitMap x).1 := by
  rcases hx.eq_or_lt with h|h
  · change 0 ≤ axial _ (lat x)
    rw [h,axial,zero_mul]
  exact (split_separated.2 x h).le

theorem smooth_low {x : S} (hx : lat x ≤ 0) : 0 ≤ (smoothMap x).1 := by
  rcases hx.eq_or_lt with h|h
  · change 0 ≤ outerAxis (lat x)
    rw [h,outerAxis,zero_mul]
  exact (smooth_separated.2 x h).le

theorem height_control (p q : V) (hh : dist p q ≤ (1:ℝ)/256) :
    (coordinates p).1 ≤ (coordinates q).1 + 1/256 := by
  rw [dist_eq_norm] at hh
  have he : |p 0-q 0| ≤ ‖p-q‖ := by
    have h := EuclideanSpace.norm_sq_eq (p-q)
    rw [Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply] at h
    apply abs_le_of_sq_le_sq _ (norm_nonneg _)
    linarith [sq_nonneg (p 1-q 1),sq_nonneg (p 2-q 2)]
  change p 0 ≤ q 0 + 1/256
  linarith [(abs_le.mp (he.trans hh)).2]

theorem first_path : ∃ A : Movie, CapPath splitMap firstMixed A := by
  have h : ∀ x, lat x < 1/4 → (vector ∘ splitMap) x = (vector ∘ firstMixed) x :=
    fun _ hx => congrArg vector (first_low hx.le).symm
  obtain ⟨J,hJ,h0,h1,hf,he⟩ := relative_regular (coords_to_immersion _ split_good.imm)
    (coords_to_immersion _ first_good.imm) h (show (0:ℝ) < 1/256 by norm_num)
  refine ⟨_,hJ,?_,?_,?_,fun _ => split_low,?_⟩
  · funext x
    simp [h0]
  · funext x
    simp [h1]
  · intro t x hx
    simp [hf t x hx]
  · intro t x hx
    have hh := height_control _ _ (he t x)
    have ht : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := smoothStep.mem t
    have hl : 0 ≤ lat x := by linarith
    have hA := split_separated.1 x hl
    have hB := first_separated.1 x hl
    simp only [linear,Function.comp_apply,map_add,map_smul,coord_vec,Prod.fst_add,
      Prod.smul_fst,smul_eq_mul] at hh
    change (coordinates (J t x)).1 ≤ -1/128
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hB ht.1]

def exchange (A : Movie) : Movie :=
  fun t x => A t x + (secondMixed x - splitMap x)

variable {A : Movie} {x : S}

theorem exchange_upper (A : Movie) (t : ℝ) (hx : -1/4 ≤ lat x) :
    exchange A t x = A t x := by rw [exchange,second_high hx,sub_self,add_zero]

theorem exchange_fixed (h : CapPath splitMap firstMixed A) (t : ℝ)
    (hx : lat x ≤ 1/16) : exchange A t x = smoothMap x := by
  rw [exchange,h.fixed t x hx,second_low (by linarith),add_sub_cancel]

theorem exchange_regular (h : CapPath splitMap firstMixed A) : Regular (exchange A) := by
  constructor
  · exact h.regular.1.add ((second_good.imm.1.comp contMDiff_snd).sub
      (split_good.imm.1.comp contMDiff_snd))
  intro t
  apply imm_of_germs
  intro x
  rcases lt_or_ge (-1/4) (lat x) with ht|ht
  · refine ⟨A t,h.regular.2 t,?_⟩
    filter_upwards [(lat_cont.tendsto x).eventually (eventually_gt_nhds ht)] with y hy
    exact exchange_upper A t hy.le
  · have hh : lat x < 1/16 := by linarith
    refine ⟨smoothMap,smooth_good.imm,?_⟩
    filter_upwards [(lat_cont.tendsto x).eventually (eventually_lt_nhds hh)] with y hy
    exact exchange_fixed h t hy.le

theorem second_path (h : CapPath splitMap firstMixed A) : CapPath secondMixed smoothMap (exchange A) := by
  refine ⟨exchange_regular h,?_,?_,?_,?_,?_⟩
  · funext x
    rw [exchange,h.left,add_sub_cancel]
  · funext x
    rcases le_or_gt (lat x) 0 with hx|hx
    · exact exchange_fixed h _ (by linarith)
    rw [exchange_upper _ _ (by linarith),h.right,first_high (by linarith)]
  · intro t x hx
    rw [exchange_fixed h _ hx,second_low (by linarith)]
  · intro x hx
    rw [second_low (by linarith)]
    exact smooth_low hx
  · intro t x hx
    rw [exchange_upper _ _ (by linarith)]
    exact h.upper _ _ hx

theorem paired_paths :
    ∃ A B : Movie, CapPath splitMap firstMixed A ∧ CapPath secondMixed smoothMap B ∧
      ∀ t x, 0 < lat x → A t x = B t x := by
  obtain ⟨H,hH⟩ := first_path
  exact ⟨H,exchange H,hH,second_path hH,fun _ _ hx => (exchange_upper _ _ (by linarith)).symm⟩

end SphereQ.Lobes
