import MorinImmersion

/-! # Four rational source points over the unique exceptional value -/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Morin

variable {t : ℝ} {p q r X : Y}

theorem cyl_injective (hp : OnSphere p) (hq : OnSphere q)
    (h1 : 0 < radiusSq p) (h2 : 0 < radiusSq q) (he : cyl p = cyl q) : p = q := by
  have hh : height p/radiusSq p = height q/radiusSq q := congrArg (fun z : Y => z.2.2) he
  rw [div_eq_div_iff h1.ne' h2.ne',height,height] at hh
  unfold OnSphere at hp hq
  have hl : 0 < 1+p.2.2*q.2.2 := by linarith [sq_nonneg (p.2.2+q.2.2)]
  have hz : p.2.2 = q.2.2 := by
    have h₃ : (p.2.2-q.2.2)*(1+p.2.2*q.2.2) = 0 := by
      linear_combination 15/16 * hh + q.2.2*hp - p.2.2*hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right hl.ne')
  have hr : radiusSq p = radiusSq q := by rw [hz] at hp;linarith
  simp only [cyl,hr,Prod.mk.injEq] at he
  have hd := (Real.sqrt_pos.mpr h2).ne'
  exact Prod.ext ((div_left_inj' hd).mp he.1) (Prod.ext ((div_left_inj' hd).mp he.2.1) hz)

def special (i : Fin 4) : Y :=
  ![(4/5,0,3/5),(-4/5,0,3/5),(0,4/5,-3/5),(0,-4/5,-3/5)] i

theorem special_norm (i : Fin 4) : ‖vector (special i)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs,one_pow]
  change OnSphere (special i)
  fin_cases i <;> norm_num [OnSphere,radiusSq,special]

def four (i : Fin 4) : S := ⟨vector (special i),mem_sphere_zero_iff_norm.mpr (special_norm i)⟩

theorem at_four (i : Fin 4) : outward (four i) = special i := coord_vec _

theorem special_radius (i : Fin 4) : radiusSq (outward (four i)) = 16/25 := by
  rw [at_four]
  fin_cases i <;> norm_num [radiusSq,special]

theorem special_pos (i : Fin 4) : 0 < radiusSq (outward (four i)) := by
  rw [special_radius]; norm_num

theorem cyl_four (i : Fin 4) : cyl (outward (four i)) = middlePoints i := by
  have h : Real.sqrt (16/25) = 4/5 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [cyl,special_radius,h,at_four]
  fin_cases i <;> norm_num [height,special,middlePoints]

theorem four_injective : Injective four := by
  intro i j h
  have he := congrArg outward h
  rw [at_four,at_four] at he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [special] at he

def south : Y := (0,0,-1)
def common : Y := wrap 0

theorem common_ne : common ≠ south := wrap_misses_poles _

theorem common_preimage (i : Fin 4) : chart 0 (four i) = common := by
  rw [chart,comp_apply,halfway_eq _ (special_pos i)]
  exact congrArg wrap ((origin_iff (cylinder_mem (special_pos i))).mpr ⟨i,cyl_four i⟩)

theorem preimage_regular {x : S} (hx : chart 0 x = X) (hne : X ≠ south) :
    0 < radiusSq (outward x) := by
  rcases (radius_nonneg (outward x)).eq_or_lt with h|h
  · exact (hne (hx.symm.trans (poles 0 (outward_on x).ne h.symm))).elim
  exact h

theorem common_full (x : S) (hx : chart 0 x = common) : ∃ i, x = four i := by
  have h := preimage_regular hx common_ne
  rw [chart,comp_apply,halfway_eq _ h] at hx
  obtain ⟨i,hi⟩ := (origin_iff (cylinder_mem h)).mp (wrap_inj hx)
  exact ⟨i,outward_inj (cyl_injective (outward_on x) (outward_on (four i)) h
    (special_pos i) (hi.trans (cyl_four i).symm))⟩

theorem south_source {x : S} (hx : chart 0 x = south) :
    outward x = (0,0,1) ∨ outward x = (0,0,-1) := by
  rcases (radius_nonneg (outward x)).eq_or_lt with h|h
  · have hh := outward_on x
    unfold OnSphere at hh
    rw [← h,zero_add] at hh
    obtain ⟨h1,h2⟩ := axis h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans (one_pow 2).symm) with he|he
    · exact Or.inl (Prod.ext h1 (Prod.ext h2 he))
    · exact Or.inr (Prod.ext h1 (Prod.ext h2 he))
  rw [chart,comp_apply,halfway_eq _ h] at hx
  exact (wrap_misses_poles _ hx).elim

theorem unique_multiple (p q r : S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : chart 0 p = X) (hq : chart 0 q = X) (hr : chart 0 r = X) : X = common := by
  by_cases hs : X = south
  · rw [hs] at hp hq hr
    have h1 := outward_inj.ne hpq
    have h2 := outward_inj.ne hpr
    have h3 := outward_inj.ne hqr
    rcases south_source hp with h|h <;> rcases south_source hq with k|k <;>
      rcases south_source hr with l|l <;> first
      | exact (h1 (h.trans k.symm)).elim
      | exact (h2 (h.trans l.symm)).elim
      | exact (h3 (k.trans l.symm)).elim
  have h1 := preimage_regular hp hs
  have h2 := preimage_regular hq hs
  have h3 := preimage_regular hr hs
  rw [chart,comp_apply,halfway_eq _ h1] at hp
  rw [chart,comp_apply,halfway_eq _ h2] at hq
  rw [chart,comp_apply,halfway_eq _ h3] at hr
  have he := triple_origin (cylinder_mem h1) (cylinder_mem h2) (cylinder_mem h3) rfl
    (wrap_inj (hq.trans hp.symm)) (wrap_inj (hr.trans hp.symm))
    (fun h => hpq (outward_inj (cyl_injective (outward_on _) (outward_on _) h1 h2 h)))
    (fun h => hpr (outward_inj (cyl_injective (outward_on _) (outward_on _) h1 h3 h)))
    (fun h => hqr (outward_inj (cyl_injective (outward_on _) (outward_on _) h2 h3 h)))
  exact hp.symm.trans (congrArg wrap he)

end SphereQ.Morin
end
