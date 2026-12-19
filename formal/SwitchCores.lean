import SwitchSphere

/-!
# The terminal axes

The return cores are embedded and regular, approach normally at the
three disjoint feet, and lie over distinct rays of the wall. They are
straight through the insertion ball and do not reenter it. These axes
are the center curves of the actual solid tube charts in SwitchSection.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


variable {L e s k q : ℝ} {i : Fin 3}

def core (L k : ℝ) (i : Fin 3) (s q : ℝ) := travel L k i s (0,q,0)

theorem core_chart (L k : ℝ) (i : Fin 3) (s : ℝ) : Chart (core L k i s) := by
  have h : Chart (fun q : ℝ => ((0,q,0):Pt)) :=
    Chart.of_inverse (r := fun X => X.2.1)
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)) contDiff_snd.fst (fun _ => rfl)
  exact (travel_chart k L s i).comp h

theorem core_start (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hq : |q| ≤ L/2) :
    core L k i s q = origin s - q • approach L i s := by
  have h : radialSq (0,q,0) ≤ (L/2)^2 := by
    simpa [radialSq] using sq_le_sq.mpr (hq.trans (le_abs_self _))
  rw [core,travel_front hL hk hs i h]
  ext <;> simp [front,origin,spin,place,approach] <;> ring

theorem core_end (hL : 0 < L) (hk : Sign k) (i : Fin 3) (s : ℝ)
    (hq : q ∈ Icc (5*L) (7*L)) :
    core L k i s q = (k*(7*L-q),site L i 0 0,site L i 0 1) := by
  rw [core,travel,route_last hL hk (by simp;linarith) hq]
  simp [site,place]

theorem core_ray (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hq : q ∈ Ioc 0 (7*L)) :
    ∃ d > (0:ℝ), (core L k i s q).2 = (a i*d,b i*d) := by
  let z := slope L i s
  let Y := route L k s z (0,q,0)
  have hu : |(0:ℝ)| ≤ L/5 := by simp; linarith
  have hd : 0 < Y.2.1 := by
    rcases le_total q (2*L) with h|h
    · have he := route_near hL hk hs hu h z 0
      let θ := z * fraction L (0,q,0)
      have hθ : |θ| ≤ 1 := by
        unfold θ
        rw [abs_mul,abs_of_nonneg (frac_range L _).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (frac_range L _).2).trans (slope_bound hL hs i)
      unfold Y
      rw [he]
      change 0 < cs θ*q - sn θ*0
      rw [mul_zero,sub_zero]
      exact mul_pos (by linarith [cs_lower hθ]) hq.1
    · exact (show 0 < 2*L by positivity).trans_le (route_far hL hk hs hu ⟨h,hq.2⟩ z 0).lower
  have hv : Y.2.2 = 0 := rfl
  exact ⟨Y.2.1,hd,by change (place i Y).2 = _; simp [place,hv]⟩

theorem core_cut (hL : 0 < L) (hk : Sign k) (hs : |s| ≤ L)
    (i : Fin 3) (hq : q ∈ Icc 0 (7*L)) :
    distSq s (core L k i s q) ≤ (L/3)^2 ↔ q ≤ L/3 := by
  let z := slope L i s
  let R := twist L z (0,q,0)
  let Y := route L k s z (0,q,0)
  have hu : |(0:ℝ)| ≤ L/5 := by simp;linarith
  change distSq s (place i Y) ≤ _ ↔ _
  rw [placed_sq]
  have hsq : R.1^2+R.2.1^2 = q^2 := by
    change radialSq R = _
    unfold R
    rw [twist_sq]
    simp [radialSq]
  constructor
  · intro h
    have hy : |Y.2.1| ≤ L/3 := by
      unfold distSq at h
      exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (Y.1-s),sq_nonneg Y.2.2]) (by positivity)
    have h₂ : q ≤ 2*L := by
      by_contra! hh
      have hf : Far L Y := route_far hL hk hs hu ⟨hh.le,hq.2⟩ z 0
      linarith [hf.lower,(abs_le.mp hy).2]
    have he : Y = (R.1 + slide L s R.2.1,R.2.1,0) := route_near hL hk hs hu h₂ z 0
    rw [he] at hy h
    change |R.2.1| ≤ _ at hy
    rw [slide_first hL (by linarith [(abs_le.mp hy).2])] at h
    simp only [distSq,add_sub_cancel_right] at h
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · intro h
    have hr : radialSq (0,q,0) ≤ (L/2)^2 := by
      simp only [radialSq]
      nlinarith [hq.1]
    have hf := travel_front hL hk hs i hr
    rw [← placed_sq i s Y]
    change distSq s (travel L k i s (0,q,0)) ≤ _
    rw [hf,front_sq]
    simpa [radialSq] using (sq_le_sq₀ hq.1 (by positivity)).mpr h

/-- Include the axial core with the three returning ones. -/
def axes (L e : ℝ) (k : Signs) (j : Fin 4) (q : ℝ) : Pt :=
  Fin.cases (motive:=fun _ => Pt) (e*(L-q),0,0) (fun i => core L (k i) i (e*L) q) j

theorem axes_label {ks : Signs} (hL : 0 < L) (ha : Sign e) (hk : Good ks)
    {j j' : Fin 4} {q q' : ℝ} (hq : q ∈ Ioc 0 (7*L)) (hq' : q' ∈ Ioc 0 (7*L))
    (h : axes L e ks j q = axes L e ks j' q') : j = j' := by
  have hs := (stage_end hL ha).bound
  have hc (i : Fin 3) {r : ℝ} (hr : r ∈ Ioc 0 (7*L)) :
      ∃ d > (0:ℝ), (axes L e ks i.succ r).2 = (a i*d,b i*d) :=
    core_ray hL (hk i) hs i hr
  have hn (i : Fin 3) {r : ℝ} (hr : r ∈ Ioc 0 (7*L)) :
      (axes L e ks i.succ r).2 ≠ (0,0) := by
    obtain ⟨d,hd,hf⟩ := hc i hr
    rw [hf]
    intro heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    have hh := unit i
    rw [(mul_eq_zero.mp h₁).resolve_right hd.ne',(mul_eq_zero.mp h₂).resolve_right hd.ne'] at hh
    norm_num at hh
  cases j using Fin.cases with
  | zero =>
    cases j' using Fin.cases with
    | zero => rfl
    | succ i => exact (hn i hq' (congrArg Prod.snd h.symm)).elim
  | succ i =>
    cases j' using Fin.cases with
    | zero => exact (hn i hq (congrArg Prod.snd h)).elim
    | succ j =>
      obtain ⟨d,hd,h₁⟩ := hc i hq
      obtain ⟨d',hd',h₂⟩ := hc j hq'
      have hh := congrArg Prod.snd h
      rw [h₁,h₂] at hh
      obtain ⟨hu,hv⟩ := Prod.mk.inj hh
      apply congrArg Fin.succ
      by_contra hne
      have hdot : (a i * a j + b i * b j) * d' = d := by
        linear_combination d * unit i - a i * hu - b i * hv
      exact hd.not_ge (hdot ▸ mul_nonpos_of_nonpos_of_nonneg (foot_angle hne) hd'.le)

theorem axes_injective {ks : Signs} (hL : 0 < L) (ha : Sign e) (hk : Good ks) :
    InjOn (fun P : Fin 4 × ℝ => axes L e ks P.1 P.2) {P | P.2 ∈ Ioc 0 (7*L)} := by
  rintro ⟨i,q⟩ hq ⟨j,r⟩ hr h
  have he : i = j := axes_label hL ha hk hq hr h
  subst j
  refine Prod.ext rfl ?_
  cases i using Fin.cases with
  | zero =>
    have hh : e*(L-q) = e*(L-r) := congrArg Prod.fst h
    rcases ha with rfl|rfl <;> change q = r <;> linarith
  | succ i => exact (core_chart L (ks i) i (e*L)).inj h

end WallSwitch
end
