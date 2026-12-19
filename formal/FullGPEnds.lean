import FullGPCharts

/-!
# Regularity at generic ends

For a constant movie the time variable drops out of the system.
Consequently full rank in one choice of charts gives full spatial
rank in every choice of charts.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology Manifold
namespace SphereQ.FullGP
open GP

variable {n : ℕ} {f : Map} {F : Movie} {t : ℝ} {p : Fin n → S} {y : Y}

theorem fixed_smooth (hf : Imm f) (c : Fin n → S) :
    ContDiff ℝ ∞ (fixed f c) := by
  apply contDiff_pi.mpr
  intro i
  exact (((hf.1.comp (param_smooth (c i))).contDiff).comp
    ((contDiff_apply ℝ P i).comp contDiff_fst)).sub contDiff_snd

theorem fixed_derivative (hf : Imm f) (c : Fin n → S) (z v : EndData n) (i : Fin n) :
    fderiv ℝ (fixed f c) z v i =
      fderiv ℝ (f ∘ param (c i)) (z.1 i) (v.1 i) - v.2 := by
  have hs := ((hf.1.comp (param_smooth (c i))).contDiff.differentiable
    (by simp) (z.1 i)).hasFDerivAt
  have hj := (hasFDerivAt_apply (𝕜:=ℝ) i z.1).comp z hasFDerivAt_fst
  have hi := (hasFDerivAt_apply (𝕜:=ℝ) i (fixed f c z)).comp z
    ((fixed_smooth hf c).differentiable (by simp) z).hasFDerivAt
  have hc := hs.comp z (f:=fun x : EndData n => x.1 i) hj
  exact DFunLike.congr_fun (hi.unique (hc.sub hasFDerivAt_snd)) v

theorem stationary (hf : Imm f) : Regular (fun _ => f) :=
  ⟨hf.1.comp contMDiff_snd,fun _ => hf⟩

theorem stationary_iff (hf : Imm f) (c : Fin n → S) (z : EndData n) :
    Surjective (fderiv ℝ (system (fun _ => f) c) (0,z)) ↔
      Surjective (fderiv ℝ (fixed f c) z) := by
  have hj := ((fixed_smooth hf c).differentiable (by simp) z).hasFDerivAt.comp
    ((0:ℝ),z) (f:=Prod.snd) hasFDerivAt_snd
  rw [show fderiv ℝ (system (fun _ => f) c) (0,z) = _ from hj.fderiv]
  exact ⟨fun h a => let ⟨v,hv⟩ := h a; ⟨v.2,hv⟩,
    fun h a => let ⟨v,hv⟩ := h a; ⟨(0,v),hv⟩⟩

theorem endpoint_of_charts (hf : Imm f)
    (h : ∀ (p : Fin n → S) (y : Y), Meets f p y → ∃ c : Fin n → S,
      (∀ i, p i ∈ (chartAt P (c i)).source) ∧
      Surjective (fderiv ℝ (fixed f c) (coords c p,y))) :
    Endpoint f n := by
  intro c z hi he
  let p := points c (0,z)
  have hp : Meets f p z.2 := meets_of_system (F:=fun _ => f) (c:=c) (z:=(0,z)) hi he
  obtain ⟨b,hb,hr⟩ := h p z.2 hp
  have h₀ := transverse_of_rank (stationary hf) ((stationary_iff hf b _).mpr hr)
  rw [(system_of_meets (F:=fun _ => f) (t:=0) hp hb).1] at h₀
  exact (stationary_iff hf c z).mp (rank_of_transverse (stationary hf) h₀)

theorem pair_end (hf : Imm f) (hp : Access.Pairs f) : Endpoint f 2 := by
  apply endpoint_of_charts hf
  intro p y h
  choose b hb using fun i => atlas (p i)
  let c := origin ∘ b
  let q := coords c p
  have hq (i) : param (c i) (q i) = p i := (chartAt P _).left_inv (hb i)
  have hn : param (c 0) (q 0) ≠ param (c 1) (q 1) := by
    rw [hq,hq]
    exact h.1.ne (by decide)
  have he : f (param (c 0) (q 0)) = f (param (c 1) (q 1)) := by rw [hq,hq,h.2,h.2]
  have hs := hp (b 0) (b 1) (q 0) (q 1) hn he
  refine ⟨c,hb,fun a => ?_⟩
  obtain ⟨v,w,hvw⟩ := hs (a 0 - a 1)
  let s := fderiv ℝ (f ∘ param (c 1)) (q 1) w
  refine ⟨(![v,w],s-a 1),?_⟩
  funext i
  rw [fixed_derivative hf]
  fin_cases i
  · change fderiv ℝ (f ∘ param (c 0)) (q 0) v - (s - a 1) = a 0
    change fderiv ℝ (f ∘ param (c 0)) (q 0) v - s = a 0 - a 1 at hvw
    rw [sub_sub_eq_add_sub,add_sub_right_comm,hvw,sub_add_cancel]
  · exact sub_sub_cancel s (a 1)

theorem triple_end (hf : Imm f) (ht : Access.Triples f) : Endpoint f 3 := by
  apply endpoint_of_charts hf
  intro p y h
  obtain ⟨c,hc,hi⟩ := ht p y h.1 h.2
  exact ⟨c,hc,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Access.triple_dim (f:=(fderiv ℝ (Access.tripleTest f c) (coords c p,y)).toLinearMap)).mp hi⟩

theorem four_end (hf : Free f) : Endpoint f 4 := by
  intro c z hi he
  exact (hf z.2 _ (meets_of_system (F:=fun _ => f) (c:=c) (z:=(0,z)) hi he)).elim

theorem end_rank (hf : Imm f) (ha : Access.Generic f) (hq : Free f)
    (h₂ : 2 ≤ n) (h₄ : n ≤ 4) : Endpoint f n := by
  interval_cases n
  · exact pair_end hf ha.pairs
  · exact triple_end hf ha.triples
  · exact four_end hq

theorem end_onto (hf : Regular F) (hr : Endpoint (F t) n) {c : Fin n → S}
    {z : EndData n} (hi : Injective (fun i => param (c i) (z.1 i)))
    (he : fixed (F t) c z = 0) :
    Surjective (fderiv ℝ (fun w : Data n => (w.1,system F c w)) (t,z)) := by
  have hs := ((system_smooth hf.1 c).differentiable (by simp) (t,z)).hasFDerivAt
  have ht := hs.comp z ((hasFDerivAt_const (𝕜:=ℝ) t z).prodMk (hasFDerivAt_id z))
  have hh : fderiv ℝ (fixed (F t) c) z = _ := ht.fderiv
  rw [(hasFDerivAt_fst.prodMk hs).fderiv]
  rintro ⟨s,a⟩
  let A := fderiv ℝ (system F c) (t,z)
  obtain ⟨v,hv⟩ := hr c z hi he (a-A (s,0))
  have ha : A (0,v) = a - A (s,0) := (DFunLike.congr_fun hh v).symm.trans hv
  refine ⟨(s,0)+(0,v),Prod.ext (add_zero _) ?_⟩
  change A (_+_) = a
  rw [map_add,ha,add_sub_cancel]

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.end_onto
#print axioms SphereQ.FullGP.end_rank
