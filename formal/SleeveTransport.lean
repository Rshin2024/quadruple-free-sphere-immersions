import SleeveExtend

/-!
# A smooth frame over the square by finitely many linear steps

Small steps along the station variable keep consecutive tangent vectors
at a positive scalar product. Add a rank-one correction carrying one
tangent to the next. It fixes the old transverse hyperplane and stays
invertible. The mesh is uniform for all times and all stations.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold RealInnerProductSpace
namespace SphereQ.Sleeves
open Tubes (Section)


abbrev Action := Y →L[ℝ] Y
abbrev Square := ℝ × ℝ

def pair : Y →L[ℝ] Y →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (innerSL ℝ (vector u)).comp vector
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      change ⟪vector (x+y),vector z⟫ = ⟪vector x,vector z⟫ + ⟪vector y,vector z⟫
      rw [map_add,inner_add_left]
    map_smul' := by
      intro a x
      apply ContinuousLinearMap.ext
      intro z
      change ⟪vector (a • x),vector z⟫ = a*⟪vector x,vector z⟫
      rw [map_smul,real_inner_smul_left] }

theorem pair_pos {u : Y} (hu : u ≠ 0) : 0 < pair u u := by
  change 0 < ⟪vector u,vector u⟫
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hu (vec_inj (h.trans (map_zero _).symm))))

def hop (g : ℝ → ℝ) (v w : Y) : Action :=
  ContinuousLinearMap.id ℝ Y + (g (pair v v) • pair v).smulRight (w-v)

theorem hop_apply (g : ℝ → ℝ) (v w y : Y) :
    hop g v w y = y + (g (pair v v)*pair v y) • (w-v) := rfl

@[simp] theorem hop_id (g : ℝ → ℝ) (v : Y) : hop g v v = ContinuousLinearMap.id ℝ Y := by
  apply ContinuousLinearMap.ext
  intro y
  rw [hop_apply,sub_self,smul_zero,add_zero]
  rfl

theorem hop_smooth {g : ℝ → ℝ} {v w : Square → Y}
    (hg : ContDiff ℝ ∞ g) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z => hop g (v z) (w z)) := by
  have hP := pair.contDiff.comp hv
  have hρ := hg.comp (hP.clm_apply hv)
  exact contDiff_const.add ((hρ.smul hP).smulRight (hw.sub hv))

theorem hop_good {g : ℝ → ℝ} {v w : Y} (h : g (pair v v) * pair v v = 1)
    (hp : 0 < pair v w) : hop g v w v = w ∧ Injective (hop g v w) := by
  constructor
  · rw [hop_apply,h,one_smul,add_sub_cancel]
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  rw [hop_apply] at hy
  have he := congrArg (pair v) hy
  rw [map_add,map_smul,map_sub,map_zero,smul_eq_mul] at he
  have hz : (g (pair v v)*pair v y)*pair v w = 0 := by
    linear_combination he + (pair v y) * h
  rw [(mul_eq_zero.mp hz).resolve_right hp.ne',zero_smul,add_zero] at hy
  exact hy

theorem mesh {T : Square → Y} (hT : ContDiff ℝ ∞ T)
    (hn : ∀ t ∈ I, ∀ q ∈ I, T (t,q) ≠ 0) :
    ∃ n : ℕ, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ t ∈ I, ∀ q ∈ I, g (pair (T (t,q)) (T (t,q))) * pair (T (t,q)) (T (t,q)) = 1) ∧
      ∀ t ∈ I, ∀ q ∈ I, ∀ u : ℝ, |u-q| ≤ 1/((n:ℝ)+1) →
        0 < pair (T (t,q)) (T (t,u)) := by
  have hK : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hpos (x : Square) (hx : x ∈ I ×ˢ I) : 0 < pair (T x) (T x) :=
    pair_pos (hn x.1 hx.1 x.2 hx.2)
  have hρ : Continuous (fun z => pair (T z) (T z)) :=
    ((pair.contDiff.comp hT).clm_apply hT).continuous
  obtain ⟨ε,hε,hc⟩ := hK.exists_forall_le' hρ.continuousOn hpos
  obtain ⟨g,hg,he⟩ := safe_recip hε
  have hp : ∀ᶠ d in 𝓝 (0:ℝ), ∀ z ∈ I ×ˢ I, 0 < pair (T z) (T (z.1,z.2+d)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hs : Continuous (fun x : ℝ × Square =>
        pair (T x.2) (T (x.2.1,x.2.2+x.1))) :=
      (((pair.contDiff.comp hT).comp contDiff_snd).clm_apply
        (hT.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_fst)))).continuous
    exact (hs.continuousAt (x:=(0,z))).eventually
      (lt_mem_nhds (by simpa using hpos z hz))
  obtain ⟨r,hr,hm⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨n,hN⟩ := exists_nat_one_div_lt hr
  refine ⟨n,g,hg,?_,?_⟩
  · intro t ht q hq
    rw [he _ (hc (t,q) ⟨ht,hq⟩),inv_mul_cancel₀ (hpos (t,q) ⟨ht,hq⟩).ne']
  intro t ht q hq u hu
  have hh : dist (u-q) 0 < r := by rw [Real.dist_eq,sub_zero];exact hu.trans_lt hN
  simpa only [add_sub_cancel] using hm hh (t,q) ⟨ht,hq⟩

def station (n i : ℕ) (q : ℝ) := 1+(i:ℝ)/((n:ℝ)+1)*(q-1)

theorem sta_mem {n i : ℕ} (hi : i ≤ n+1) {q : ℝ} (hq : q ∈ I) :
    station n i q ∈ I := by
  have h1 : (i:ℝ) ≤ n+1 := by exact_mod_cast hi
  have h2 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr h1
  have h3 : 0 ≤ (i:ℝ)/((n:ℝ)+1) := by positivity
  unfold station
  constructor <;> nlinarith [hq.1,hq.2]

theorem sta_close (n i : ℕ) {q : ℝ} (hq : q ∈ I) :
    |station n (i+1) q - station n i q| ≤ 1/((n:ℝ)+1) := by
  have hh : station n (i+1) q - station n i q = (q-1)/((n:ℝ)+1) := by
    simp only [station,Nat.cast_add,Nat.cast_one]
    ring
  rw [hh,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩) (by positivity)

theorem transport {T : Square → Y} {C : ℝ → Full}
    (hT : ContDiff ℝ ∞ T) (hn : ∀ t ∈ I, ∀ q ∈ I, T (t,q) ≠ 0)
    (hc : ContDiff ℝ ∞ C) (hi : ∀ t ∈ I, Injective (C t))
    (h1 : ∀ t ∈ I, C t (1,0) = T (t,1)) :
    ∃ B : Square → Full, ContDiff ℝ ∞ B ∧ (∀ t, B (t,1) = C t) ∧
      ∀ t ∈ I, ∀ q ∈ I, Injective (B (t,q)) ∧ B (t,q) (1,0) = T (t,q) := by
  obtain ⟨n,g,hg,hu,hm⟩ := mesh hT hn
  have move (i : ℕ) (hi' : i ≤ n+1) :
      ∃ B : Square → Full, ContDiff ℝ ∞ B ∧ (∀ t, B (t,1) = C t) ∧
        ∀ t ∈ I, ∀ q ∈ I, Injective (B (t,q)) ∧ B (t,q) (1,0) = T (t,station n i q) := by
    induction i with
    | zero =>
      exact ⟨fun z => C z.1,hc.comp contDiff_fst,fun _ => rfl,
        fun t ht _ _ => ⟨hi t ht,by simpa [station] using h1 t ht⟩⟩
    | succ i ih =>
      have hj := (Nat.le_succ i).trans hi'
      obtain ⟨B,hB,hB1,hBi⟩ := ih hj
      let v := fun (i : ℕ) (z : Square) => T (z.1,station n i z.2)
      have hv (j : ℕ) : ContDiff ℝ ∞ (v j) := by
        unfold v station
        apply hT.comp (f:=fun z : Square => (z.1,1+(j:ℝ)/((n:ℝ)+1)*(z.2-1)))
        fun_prop
      refine ⟨fun z => (hop g (v i z) (v (i+1) z)).comp (B z),
        (hop_smooth hg (hv i) (hv _)).clm_comp hB,?_,?_⟩
      · intro t
        simp [v,station,hB1]
      intro t ht q hq
      have hq' := sta_mem hj hq
      obtain ⟨he,hinj⟩ := hop_good (hu t ht _ hq') (hm t ht _ hq' _ (sta_close n i hq))
      exact ⟨hinj.comp (hBi t ht q hq).1,
        by rw [ContinuousLinearMap.comp_apply,(hBi t ht q hq).2]; exact he⟩
  obtain ⟨B,hB,hB1,hBi⟩ := move (n+1) le_rfl
  refine ⟨B,hB,hB1,fun t ht q hq => ?_⟩
  have hs : station n (n+1) q = q := by
    simp [station,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  simpa only [hs] using hBi t ht q hq

end SphereQ.Sleeves
end
